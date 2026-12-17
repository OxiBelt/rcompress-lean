import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.SourcePool

namespace Experiments.MHPlanStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "names,needs,banks,withCap,blank,slots"
  for t in [0,1,4,16,64] do
    let l : Masks.Library := ⟨s,Array.replicate t s.dict.words,#[]⟩
    for n in [0,1,8,32,64] do
      let xs := (List.range n).map fun i => Need.mk ((i*6+1)%l.count) ((i*7+1)%9)
      let pool := allocate .compact l xs
      let mut used := 0
      let mut slots := 0
      for (entry,i) in pool.toList.zipIdx do
        let k := demand xs i
        let fresh := Page.make .compact k s.dict
        unless entry == fresh.masks do throw <| IO.userError "pool"
        if k > 0 then used := used+1
        else unless entry == blank do throw <| IO.userError "default"
        slots := slots+fresh.slots
      unless pool.size == t+1 && used ≤ n do throw <| IO.userError "shape"
      IO.println s!"{l.count},{n},{pool.size},{used},{pool.size-used},{slots}"

end Experiments.MHPlanStudy
