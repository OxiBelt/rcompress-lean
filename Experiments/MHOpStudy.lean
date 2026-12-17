import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.ActiveBindings

namespace Experiments.MHOpStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let ops := #[Action.identity,.omitLast 1,.first .ferment,.first (.shift 12),.all .ferment,.all (.shift 6)]
  let groups := ops.map fun op => #[Transform.mk [] op []]
  let l : Masks.Library := ⟨s,Array.replicate 7 s.dict.words,groups⟩
  let bs := (List.range 48).map fun i => Binding.mk (UInt8.ofNat (i%8)) (UInt8.ofNat (i/8))
  IO.println "count,eligible,uniform,filtered,removed,probes"
  for len in [8,16,24,32,33,36,40,44,48] do
    let live := bs.take len
    let policy : Policy := fun i _ => if i < 32 then 12 else 2
    let full := cover policy l live
    let reduced := filtered policy l live
    let ys := pages .compact l reduced live
    let mut active := 0
    let mut tests := 0
    for (p,i) in ys.zipIdx do
      let expected := decide (i ≥ 32)
      unless eligible p.dict == expected do throw <| IO.userError "kind"
      if expected then active := active+1
      for j in [0,1,2,4,7,9,12,13] do
        unless Page.get .compact p 4 j == p.dict.get 4 j do throw <| IO.userError "lookup"
        tests := tests+1
    let u := footprint l full
    let v := footprint l reduced
    unless v ≤ u do throw <| IO.userError "increased"
    IO.println s!"{len},{active},{u},{v},{u-v},{tests}"

end Experiments.MHOpStudy
