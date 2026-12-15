import RCompress.Formats.Container.SemanticGaps

open RCompress RCompress.Container Placement Experiments.Box

namespace NMaskStudy

def inputs : List (String × List Piece) :=
  let xs := Experiments.Interrupt.five
  let start := data .whole (xs.take 10) (.br 2)
  let endAt := data .whole (xs.drop 10) (.keep 3)
  let use := data .whole (Shared.encode #[65,66] 2 17) (.shared 17 [⟨false,.chunk 5⟩])
  [("raw",List.replicate 8 (Store.piece [])),
   ("previous",[start,.padding 1,endAt]),
   ("shared",[Store.piece [65,66],use]),
   ("combination",[Store.piece [65,66],start,.padding 21,.padding 0,endAt,use]),
   ("many",(List.range 16).flatMap fun _ => [start,.padding 4,endAt]),
   ("mixed",annotated Access.Examples.key)]

def run (s : Brotli.Standard) (name : String) (ps : List Piece) (c : Convention) : IO Unit := do
  let p : Policy := {profile := ⟨c,false⟩,key := some Access.Examples.key}
  let some base := Transport.payload p s 512 ps | throw <| IO.userError s!"bad source {name}"
  let all := Joint.live ps
  let saved := Transport.safe ps
  let mut tested := 0
  let mut shifted := 0
  let mut broken := 0
  unless (Transport.flags ps).length == ps.length+1 && saved == all.filter (Transport.accepted ps) do
    throw <| IO.userError "filter"
  for r in all do
    let gap := Batch.gap ps r.query
    let some d := gap.pick | throw <| IO.userError "choice"
    for a in [Joint.Spelling.canonical gap d,Joint.Spelling.Samples.make gap 3 3 true,
        Joint.Spelling.Samples.make gap 9 9 false] do
      let bytes := a.bytes gap p.profile
      unless inspect p.profile bytes == some (a.record gap p.profile) do
        throw <| IO.userError "structure"
      let g := Transport.shift gap.pos a.index.size
      let fixed := ps.map (Transport.piece g) == ps
      let result := Stream.Packed.decode true p s 512 Stream.full [bytes]
      unless saved.contains r == (fixed && result.isSome) do throw <| IO.userError "characterization"
      if saved.contains r then
        unless result == some (Transport.publish g base) do throw <| IO.userError "resources"
      if !fixed then shifted := shifted+1
      if Transport.barrier gap.right then broken := broken+1
      tested := tested+1
  IO.println s!"{name},{c == .ordering},{ps.length},{Transport.threshold ps},{all.length},{saved.length},{tested},{shifted},{broken}"

end NMaskStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "source,ordering,chunks,threshold,structural,eligible,spelling_checks,moved_targets,blocked"
  for c in [Convention.main,.ordering] do
    for (n,ps) in NMaskStudy.inputs do NMaskStudy.run s n ps c
