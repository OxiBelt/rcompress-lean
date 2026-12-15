import RCompress.Cost.SupportSeparation
import RCompress.Prefix.Histogram
import RCompress.Formats.Deflate.ZeroHeader

open RCompress Wire PrefixCode Deflate Deflate.Surplus

namespace DScaleStudy

def train (k : Nat) (merged : Bool) : IO (Nat × Nat × Nat) := do
  let b := books merged
  let x := (List.range 286).map (freq k merged)
  let optimal := PM.sparse x 15
  let amount := PM.pathCost x optimal
  let table := Dynamic.make .complete 286 (optimal ++ [1])
  let some learned := table | throw <| IO.userError "training"
  let bits := Describe.Zeros.bits b
  let some (r,[]) := Dynamic.readHeader .complete bits | throw <| IO.userError "header"
  unless r.literals == b.literals && PM.pathCost x b.literals == amount &&
      amount == Surplus.minimum k merged && (width optimal 285 == 0) == merged do
    throw <| IO.userError "duality"
  return (amount,bits.length,(Describe.Zeros.bits learned).length)

end DScaleStudy

def main : IO Unit := do
  IO.println "scale,merged_bits,ordinary_bits,difference,merged_header,ordinary_header,trained_merged,trained_ordinary"
  for k in [1,2,3,4,5,8,16,32,64,128,256,1024,2^32,2^64,2^128] do
    let (a,h,g) ← DScaleStudy.train k true
    let (b,j,w) ← DScaleStudy.train k false
    unless b == a+2*k do throw <| IO.userError "gap"
    IO.println s!"{k},{a},{b},{b-a},{h},{j},{g},{w}"
