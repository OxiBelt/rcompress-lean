import RCompress.Formats.Brotli.Segmentation.SnapshotGap
import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Masks.StagedBindings

namespace Experiments.MHMatchStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let t : Tables := {
    words := List.replicate 4 Tile.Bank.Gap.raw
    recipes := [Search.Length.Saturated.bank] }
  let l := library s t
  IO.println "names,bindings,period,banks,assigned,pooled,checks"
  for n in [1,4,16,32,64] do
    for period in [1,2,3,5] do
      let bs := (List.range n).map fun i =>
        Binding.mk (UInt8.ofNat (4-i%period)) (UInt8.ofNat ((i/period)%2))
      let policy : Policy := fun i _ => (i*11+1)%17
      let xs := requests l policy bs
      let p := allocate .compact l xs
      let ps := pages .compact l xs bs
      unless ps.map Page.dict == bs.map l.dict do throw <| IO.userError "bindings"
      let mut own := 0
      let mut checked := 0
      for ((b,z),i) in (bs.zip ps).zipIdx do
        let a := policy i b
        let d := l.dict b
        let row := Page.make .compact a d
        own := own+row.slots
        unless z.slots ≥ row.slots do throw <| IO.userError "cover"
        for k in [4,7,24] do
          for id in [0,a,a+1,d.capacity k-1,d.capacity k] do
            unless Page.get .compact z k id == d.get k id do throw <| IO.userError "answer"
            checked := checked+1
      let total := (p.toList.map fun r => (r.toList.map Array.size).sum).sum
      unless total ≤ own do throw <| IO.userError "allocation"
      IO.println s!"{l.count},{n},{period},{p.size},{own},{total},{checked}"

end Experiments.MHMatchStudy
