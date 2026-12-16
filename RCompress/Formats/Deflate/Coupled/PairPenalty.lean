import RCompress.Formats.Deflate.Coupled.PairMinimum

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

def intervals (i : Nat) :=
  (2 ≤ i ∧ i ≤ 14) ∨ (103 ≤ i ∧ i ≤ 115) ∨
  (140 ≤ i ∧ i ≤ 152) ∨ (241 ≤ i ∧ i ≤ 253)

theorem locations {i : Nat} (small : i < 256) : Forced i ↔ intervals i := by
  unfold Forced Band.Region slack edge excess intervals
  omega

theorem count : (List.range 256).countP (fun i => decide (Forced i)) = 52 := by
  decide +kernel

theorem difference (x : UInt8) :
    ((model x).raw [.lit x]).length =
      Band.optimum x + if Forced x.toNat then 1 else 0 := by
  have h := (wire x).1
  have body := (paid x).2.1
  have first := Band.penalty x
  have floor := (Band.optimal h).1
  rw [Band.size] at first floor
  split
  next yes =>
    have := (separation x).mp yes _ _ _ h body
    omega
  next no =>
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_gt
    intro worse
    apply no
    apply (separation x).mpr
    intro b v m valid both
    have smaller := (attains x).2 _ _ _ valid both
    have low := (unique h).2.2
    have high := (unique valid).2.2
    omega

theorem noOtherBook {x : UInt8} {b : Learned.Model} {v : Bytes} {n : Nat}
    (ok : Single x b v n) (best : v.length = Band.optimum x)
    (hit : intervals x.toNat) : 3 ≤ usedBits b x := by
  have lo := (pair (unique ok).1).1
  have yes := (separation x).mp ((locations x.toNat_lt).mpr hit) _ _ _ ok
  omega

end RCompress.Deflate.Coupled.Pairs
