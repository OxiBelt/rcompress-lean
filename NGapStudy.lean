import RCompress.Formats.Container.GapSemantics

open RCompress RCompress.Container Placement Joint Experiments.Box

namespace NGapStudy

def inputs : List (String × List Piece) :=
  let xs := Experiments.Interrupt.five
  let first := data .first (xs.take 10) (.br 2)
  let last := data .last (xs.drop 10) (.keep 3)
  let repeated := data .whole (Shared.encode #[65,66] 2 9) (.shared 9 [⟨false,.resource 5⟩])
  [("continued",[first,.padding 3,.padding 0,last]),
   ("multipart",[data .first [65],.padding 1,data .last [66],repeated]),
   ("raw",[Store.piece [65,66],Store.piece [2],repeated]),
   ("mixed",annotated Access.Examples.key),
   ("bad-order",[Store.piece [1],last]),
   ("no-channel",[Store.piece [1],data .whole [] (.keep 0)])]

def run (std : Brotli.Standard) (conv : Convention) (name : String) (ps : List Piece) : IO Unit := do
  let p : Policy := {profile := ⟨conv,false⟩,key := some Access.Examples.key}
  let mut verified := 0
  let mut blocked := 0
  let mut stale := 0
  let mut ok := 0
  let mut unplaced := 0
  for i in [:ps.length+1] do
    let g := Batch.gap ps i
    unless g.allowed do
      unplaced := unplaced+1
      continue
    let some chosen := g.pick | throw <| IO.userError "position"
    for a in [Spelling.canonical g chosen,Spelling.Samples.make g 2 3 true,
        Spelling.Samples.make g 9 9 false] do
      let xs := a.bytes g p.profile
      unless inspect p.profile xs == some (a.record g p.profile) do
        throw <| IO.userError "structure"
      let f := Transport.shift g.pos a.index.size
      let fixed := ps.all (fun v => Transport.piece f v == v)
      let barrier := Transport.barrier g.right
      for k in [0,4,11,512] do
        let parts := [xs.take g.pos,a.prefixBytes,xs.drop (g.pos+a.index.size)]
        let result := Stream.Packed.decode true p std k Stream.full parts
        unless result == Stream.Extraction.decode p std k Stream.full [xs] do
          throw <| IO.userError "partition"
        if barrier then
          blocked := blocked+1
          unless result.isNone do throw <| IO.userError "continuation"
        else if fixed then
          verified := verified+1
          let original := Transport.payload p std k ps
          unless result == original.map (Transport.publish f) do
            throw <| IO.userError "outcome"
          if result.isSome then ok := ok+1
        else stale := stale+1
  IO.println s!"{conv == .ordering},{name},{ps.length+1},{unplaced},{verified},{ok},{blocked},{stale}"

end NGapStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,source,gaps,ineligible,fixed_checks,accepted,barriers,stale"
  for c in [Convention.main,.ordering] do
    for (name,ps) in NGapStudy.inputs do NGapStudy.run std c name ps
