import RCompress.Formats.Shared.Search.Trade.ChoiceCover

namespace Experiments.MACoverStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "family,left,right,rawCombinations,prunedCombinations,final"
  let make := fun m n =>
    (List.range n).map fun i =>
      Point.mk ⟨(m*i+7)%31,(17*i+11*m)%13,(11*i+7*m)%19⟩ []
  for f in [1,2,3,7,16,31] do
    for n in [0,1,2,4,8,16,32,64] do
      let a := make f n
      let b := make (f+1) (n+1)
      let full := cross a b
      let less := cross (thin a) (thin b)
      let x := (thin full).map Point.bill
      let y := (thin less).map Point.bill
      unless x.length == y.length && x.all y.contains &&
          full.all (fun z => y.any fun c => decide (c.Fits z.bill)) do
        throw <| IO.userError "product"
      IO.println s!"{f},{a.length},{b.length},{full.length},{less.length},{x.length}"

end Experiments.MACoverStudy
