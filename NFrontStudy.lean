import RCompress.Formats.Container.SafeFrontier

open RCompress RCompress.Container Placement Experiments.Box

namespace NFrontStudy

def inputs : List (String × List Piece) :=
  let x := Experiments.Interrupt.five
  let start := data .whole (x.take 10) (.br 2)
  let endAt := data .whole (x.drop 10) (.keep 3)
  let single := Store.piece []
  let refs (n : Nat) := List.replicate n single ++
    [Store.piece [1,2],data .whole (Shared.encode #[1,2] 2 17)
      (.shared 17 [⟨false,.resource (5+4*n)⟩])]
  [("multipart",[data .first [65],data .last [66],
     data .whole (Shared.encode #[65,66] 2 9) (.shared 9 [⟨false,.resource 5⟩])]),
   ("mixed",annotated Access.Examples.key),("three",Joint.Examples.triple)] ++
    ([0,1,2,3,5,12,20].map fun i => (s!"after-{i}",refs i)) ++
    ([0,1,2,3,5,12,20].map fun i =>
      (s!"partial-{i}",List.replicate i single ++ [start,.padding 0,endAt,single]))

def check (std : Brotli.Standard) (ps : List Piece) (tag : String) : IO Unit := do
  let p : Policy := {key := some Access.Examples.key}
  let some base := Transport.payload p std 1024 ps | throw <| IO.userError "source"
  let eligible := Transport.safe ps
  let front := Transport.plan ps
  let late := (Joint.plan ps).filter (Transport.accepted ps)
  let detached := Joint.live ps
  let mut actual := #[]
  let mut tries := 0
  for x in detached do
    let g := Batch.gap ps x.query
    let some d := g.pick | throw <| IO.userError "gap"
    for a in [Joint.Spelling.canonical g d,Joint.Spelling.Samples.make g 2 3 true,
        Joint.Spelling.Samples.make g 9 9 false] do
      let wire := a.bytes g {}
      let f := Transport.shift g.pos a.index.size
      let good := ps.map (Transport.piece f) == ps
      let result := Stream.Extraction.decode p std 1024 Stream.full [wire]
      tries := tries+1
      unless inspect {} wire == some (a.record g {}) do throw <| IO.userError "structure"
      if good && result.isSome then actual := actual.push (a.measure .stream g {})
  let best := actual.filter fun c => !(actual.any (fun d => decide (Trade.Beats d c)))
  unless eligible.all (fun x => actual.contains x.cost) &&
      best.all (fun c => front.any (·.cost == c)) && front.all (fun a => best.contains a.cost) &&
      front == Trade.Sweep.frontier eligible do throw <| IO.userError "front"
  for x in front do
    let f := Transport.shift x.pos x.span
    let wire := Trade.render ps {} x
    let result := Stream.Packed.decode true p std 1024 Stream.full [wire.take x.pos,wire.drop x.pos]
    unless result == some (Transport.publish f base) &&
        Stream.Pressure.cost p std 1024 Stream.full wire == x.cost.queue do
      throw <| IO.userError "selected"
  let lost := front.countP (fun c => !(late.contains c))
  IO.println s!"{tag},{ps.length},{detached.length},{eligible.length},{front.length},{late.length},{lost},{tries},{actual.size}"

end NFrontStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "workload,chunks,structural,eligible,front,post_filter,missed,spellings,qualified"
  for (name,ps) in NFrontStudy.inputs do NFrontStudy.check s ps name
