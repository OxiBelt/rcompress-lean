import RCompress.Formats.Container.SourceLimit

open RCompress RCompress.Container Placement Experiments.Box

namespace NBoundStudy

def run (n index : Nat) (tag : String) (refs : List Ref) : IO Unit := do
  let item := data .whole [] (.shared 0 refs)
  let ps := (List.replicate index (Store.piece [])) ++ item ::
    (List.replicate (n-index) (Store.piece []))
  let bound := Transport.threshold ps
  let mut checks := 0
  let mut valid := 0
  for width in [1,4,127,128,16384,2^63] do
    let mut ended := false
    for i in [:ps.length+1] do
      let g := Batch.gap ps i
      let f := Transport.shift g.pos width
      let unchanged := ps.map (Transport.piece f) == ps
      unless unchanged == (bound ≤ g.pos) do throw <| IO.userError "fixed"
      if unchanged then
        if ended then throw <| IO.userError "nonmonotone"
        valid := valid+1
      else ended := true
      checks := checks+1
  IO.println s!"{n},{index},{tag},{refs.length},{bound},{checks},{valid}"

end NBoundStudy

def main : IO Unit := do
  let inputs : List (String × List Ref) :=
    [("none",[]),("hash",[⟨false,.hash (List.replicate 32 7)⟩]),
     ("first",[⟨false,.resource 5⟩]),("mix",[⟨false,.resource 5⟩,⟨true,.chunk 29⟩]),
     ("large",[⟨true,.chunk (2^63-1)⟩]),
     ("full",⟨true,.resource 5⟩::(List.range 15).map (fun i => ⟨false,.chunk (9+4*i)⟩))]
  IO.println "extra,index,case,refs,threshold,checks,fixed"
  for n in [0,1,4,18,32] do
    for i in [0,n/2,n].eraseDups do
      for (tag,refs) in inputs do NBoundStudy.run n i tag refs
