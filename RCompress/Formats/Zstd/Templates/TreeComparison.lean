import RCompress.Formats.Zstd.Templates.Workload

namespace RCompress.Zstd.Templates
open Wire Huffman

def immediate (a : Pairs.Origin) (n m : Nat) :=
  if installCost a n < storedCost n then
    6+installCost a n+min (reuseCost m) (storedCost m)
  else 6+storedCost n+min (installCost a m) (storedCost m)

def both (a : Pairs.Origin) (n m : Nat) := 6+installCost a n+reuseCost m

def lookAhead (a : Pairs.Origin) (n m : Nat) :=
  min (immediate a n m) (both a n m)

theorem allCases (a : Pairs.Origin) (n m : Nat) :
    lookAhead a n m =
      min (storedPair n m) (min (6+storedCost n+installCost a m)
        (min (6+installCost a n+storedCost m) (both a n m))) := by
  unfold lookAhead immediate storedPair both installCost
  split <;> omega

theorem loss (a : Pairs.Origin) (n m : Nat) :
    immediate a n m ≤ lookAhead a n m + Reduction.bound a ∧
    immediate a n m ≤ lookAhead a n m + 14 := by
  have cap := (Reduction.compactBound a).2.2.2
  unfold lookAhead immediate both installCost
  split <;> omega

theorem equality : immediate 240 38 38 = 88 ∧ lookAhead 240 38 38 = 74 := by decide +kernel

end RCompress.Zstd.Templates
