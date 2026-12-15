import RCompress.Formats.Deflate.PackedPrices

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse
namespace DZipStudy
open JointKey

def check (name : String) (rows : List (List Nat)) : IO Unit := do
  let mut keys : Std.HashMap Nat (Nat × List Nat) := {}
  let mut reference : Std.HashSet (Nat × List Nat) := {}
  let mut largest := 0
  let mut cols := 0
  for xs in rows do
    let bs := batches xs
    let key := Bucket.key bs
    let pair := (JointKey.encode bs,(Zero.lengths bs).mergeSort (fun a b => decide (a ≤ b)))
    let p := Bucket.number bs
    let offset := Bucket.base p
    let widths := Bucket.weights p
    let pos := (List.range 18).filter (fun i => Bucket.base i ≤ key)
    let v := Weighted.restore (Bucket.grid.drop (17-p)) widths (18*p) (Bucket.limit p) (key-offset)
    unless key < 2^181 && p ≤ 17 && xs.length ≤ 318 && v == Bucket.vector bs &&
        pos.getLast? == some p && v.length == p+122 do throw <| IO.userError "repr"
    if let some old := keys[key]? then
      unless old == pair do throw <| IO.userError "cost"
    keys := keys.insert key pair
    reference := reference.insert pair
    largest := max largest (key.log2+1)
    cols := max cols v.length
  unless reference.size == keys.size do throw <| IO.userError "separation"
  IO.println s!"{name},{rows.length},{keys.size},{largest},{cols}"

def stripe (p r : Nat) : List Nat :=
  ((List.replicate p (List.replicate 18 0 ++ [1])).flatten ++ List.replicate r 0).take 318

end DZipStudy

def main : IO Unit := do
  IO.println "family,inputs,distinct,max_bits_at_least_one,max_columns"
  for i in [4,5,6,318] do
    DZipStudy.check s!"grid-{i}" (JointKey.sample i)
  let stripes := (List.range 18).flatMap fun p => (List.range 40).map (DZipStudy.stripe p)
  DZipStudy.check "stripes" stripes
