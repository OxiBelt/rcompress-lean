import RCompress.Formats.Shared.Search.Trade.CostAntichain

namespace Experiments.MAInsertStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "family,candidates,distinct,retained,orderStable,covered"
  for k in [:5] do
    for n in [0,1,2,4,8,32,64,128,256] do
      let items := (List.range n).map fun i =>
        let c : Trade.Bill := match k with
          | 0 => ⟨i,i,i⟩
          | 1 => ⟨i,n-i,0⟩
          | 2 => ⟨i%8,7-i%8,i%4⟩
          | 3 => ⟨i*311%67,i*41%73,(i+7)*17%43⟩
          | _ => ⟨42,0,0⟩
        Point.mk c []
      let original := (items.map Point.bill).eraseDups
      let expected := original.filter fun x => !(original.any fun y => y != x && decide (y.Fits x))
      let fast := (thin items).map Point.bill
      let rev := (thin items.reverse).map Point.bill
      for zs in [fast,rev] do
        unless zs.length == expected.length && expected.all zs.contains &&
            original.all (fun x => zs.any fun y => decide (y.Fits x)) do
          throw <| IO.userError "front"
      IO.println s!"{k},{n},{original.length},{fast.length},{fast == rev},true"

end Experiments.MAInsertStudy
