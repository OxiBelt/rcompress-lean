import RCompress.Cost.CombSharp
import RCompress.Prefix.OmitTop

open RCompress PrefixCode PrefixCode.Bid

def main : IO Unit := do
  IO.println "depth,n,slot_price,peak,spare,alternative,optimum,error,reverse_error"
  for b in [3:33] do
    let xs := Comb.exampleWeights b
    let p := price b xs
    let v := first b xs
    let u := build b xs
    let w := Comb.cheap b
    let alternative := PM.pathCost xs u
    let optimal := PM.pathCost xs w
    let rev := PM.pathCost xs.reverse (build b xs.reverse)
    unless p == Comb.cut b && u == Comb.output b && v.depths == Comb.under b &&
        v.gap == Comb.quarter b - 1 && PM.area b u == 2^b && PM.area b w == 2^b &&
        PM.pathCost xs (PM.fast xs b) == optimal && alternative+b == optimal+peak xs do
      throw <| IO.userError "construction"
    IO.println s!"{b},{xs.length},{p},{peak xs},{v.gap},{alternative},{optimal},{alternative-optimal},{rev-optimal}"
