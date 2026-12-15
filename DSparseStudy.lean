import RCompress.Formats.Deflate.SparsePrices

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse
namespace DSparseStudy
open JointKey Bucket

def test (name : String) (rows : List (List Nat)) (read test : Nat) : IO Unit := do
  let mut fast := 0
  let mut slow := 0
  let mut dense := 0
  let mut sparseCharge := 0
  let mut peak := 0
  let mut seen := 0
  for xs in rows do
    let bs := batches xs
    let p := number bs
    let steps := schedule bs
    let a := sparsePrice read test bs
    let b := densePrice read bs
    unless Bucket.sparse bs == Bucket.key bs && steps.length ≤ 150 && p ≤ 16 &&
        steps.all (· ≤ 318) && (122*test > 94*read || a ≤ b) do
      throw <| IO.userError "schedule"
    fast := fast+(decide (a < b)).toNat
    slow := slow+(decide (a > b)).toNat
    dense := dense+b
    sparseCharge := sparseCharge+a
    peak := max peak steps.length
    seen := seen+steps.length
  IO.println s!"{name},{read},{test},{rows.length},{seen},{peak},{dense},{sparseCharge},{fast},{slow}"

end DSparseStudy

def main : IO Unit := do
  IO.println "family,read,test,inputs,reads,max_reads,dense,sparse,sparse_wins,dense_wins"
  for (r,t) in [(1,0),(61,47),(1,1),(2,3)] do
    DSparseStudy.test "sharp" [JointKey.Bucket.exampleWidths] r t
    DSparseStudy.test "small" (JointKey.sample 5) r t
    DSparseStudy.test "grid" (JointKey.sample 318) r t
