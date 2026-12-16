import RCompress.Formats.Deflate.Coupled.IsolatedWidth

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire Describe

variable {m : Metadata} {prev : Option Nat} {rs : List Run} {xs : List Nat}

theorem account (ok : Plan (Describe.prices m) prev xs rs) :
    ∃ l : Nat, 2*xs.length ≤ 5*cost (Describe.prices m) rs + 236*l ∧
      8*l ≤ cost (Describe.prices m) rs ∧ l*(Describe.prices m 18+7) ≤ cost (Describe.prices m) rs ∧
      (0 < l → 0 < Describe.prices m 18) := by
  obtain ⟨path,eq⟩ := ok.encode (correspond m)
  obtain ⟨s,bill⟩ := Floor.recorded path
  have capacity := bill.capacity
  have price := bill.price
  have live := bill.live.2.2.1
  rw [eq] at price capacity
  rw [Floor.Totals.bill] at price
  have bound : s.longs*((Floor.prices m).big+7) ≤ cost (Describe.prices m) rs := by omega
  refine ⟨s.longs,capacity,?_,bound,live⟩
  by_cases active : 0 < s.longs
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show 8 ≤ (Floor.prices m).big+7 by
      have := live active;omega)) bound
  · have := Nat.eq_zero_of_not_pos active;omega

theorem mark_price (ok : Plan (Describe.prices m) prev xs rs) (many : 179 ≤ xs.length)
    (small : cost (Describe.prices m) rs ≤ 24) :
    0 < Describe.prices m 18 ∧ 2*(Describe.prices m 18+7) ≤ cost (Describe.prices m) rs := by
  obtain ⟨l,range,_,paid,on⟩ := account ok
  have two : 2 ≤ l := by omega
  exact ⟨on (by omega),Nat.le_trans (Nat.mul_le_mul_right _ two) paid⟩

theorem exactly_two {a b : Nat} {ls ms : List Run}
    (left : Plan (Describe.prices m) none (List.replicate a 0) ls)
    (right : Plan (Describe.prices m) (some 1) (List.replicate b 0) ms)
    (sum : a+b = 255) (budget : cost (Describe.prices m) ls + cost (Describe.prices m) ms ≤ 16) :
    cost (Describe.prices m) ls + cost (Describe.prices m) ms = 16 ∧
      (a = 0 ∨ b = 0 ∨ (117 ≤ a ∧ a ≤ 138)) := by
  obtain ⟨l,range,paid,_⟩ := account left
  obtain ⟨r,other,more,_⟩ := account right
  rw [List.length_replicate] at range other
  have lo : 2 ≤ l+r := by omega
  have eq : l+r = 2 := by omega
  have ca : cost (Describe.prices m) ls = 8*l := by omega
  have cb : cost (Describe.prices m) ms = 8*r := by omega
  have branches : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases branches with h|h|h <;> omega

end RCompress.Deflate.Coupled
