import RCompress.Cost.MixActive
import RCompress.Prefix.MassSubset

namespace RCompress.Deflate.Screen
open RCompress.Deflate.Dynamic Describe PrefixCode

variable {p : Prices} {m : Metadata} {r : Run} {rs : List Run} {xs : List Nat}
    {prev : Option Nat} {x : Nat}

/-- Only the group x can use the shortest price. Discount all
    commands in that group even if they have different symbols. -/
def flat (x i : Nat) := if i = x then 1 else 2

def Mix.fee (s : Mix) (x : Nat) :=
  s.ones*flat x 1 + s.other*flat x 0 + s.same*(flat x 16+2) +
  s.shortZero*(flat x 17+3) + s.long*(flat x 18+7)

def Single (p : Prices) (x : Nat) := ∀ i, i ≤ 18 → 0 < p i → flat x (group i) ≤ p i

theorem collide {i j k : Nat} (a : i ≤ 18) (b : j ≤ 18) (c : k ≤ 18)
    (diff : i ≠ j) (first : prices m i = 1) (second : prices m j = 1)
    (live : 0 < prices m k) : k = i ∨ k = j := by
  by_cases hit : k = i ∨ k = j
  · exact hit
  have shape : [i,j,k].Nodup := by simp;omega
  have cap := portion m.safe shape (by simp [scatter];omega)
  change scaledUnit 7 (prices m i) + (scaledUnit 7 (prices m j) +
    (scaledUnit 7 (prices m k)+0)) ≤ 128 at cap
  rw [first,second,show scaledUnit 7 1 = 64 from rfl,scaledUnit,ite_eq_right (by omega)] at cap
  have := Nat.two_pow_pos (7-prices m k)
  omega

theorem allowedPrice {d : Nat} (low : 2 ≤ d) (hi : d < 16)
    (one : 0 < prices m 1) (other : 0 < prices m d) (big : 0 < prices m 18) :
    ∃ x, Single (prices m) x := by
  by_cases found : ∃ i, i ≤ 18 ∧ prices m i = 1
  · obtain ⟨i,fi,v⟩ := found
    refine ⟨group i,?_⟩
    intro j fj nonzero
    by_cases e : prices m j = 1
    · have eq : i = j := by
        by_cases ne : i ≠ j
        · have h := collide fi fj (by decide : 1 ≤ 18) ne v e one
          have h := collide fi fj (by omega : d ≤ 18) ne v e other
          have h := collide fi fj (by decide : 18 ≤ 18) ne v e big
          omega
        · exact Classical.byContradiction ne
      simp [flat,eq,e]
    · unfold flat;split <;> omega
  · refine ⟨0,?_⟩
    intro j fj on
    have ne : prices m j ≠ 1 := fun h => found ⟨_,fj,h⟩
    unfold flat;split <;> omega

theorem weighted (e : Single p x) (ok : Allowed p prev r) :
    (tally r.symbol).fee x ≤ charge p r := by
  have cap := ok.2.1.1
  have low := e _ cap ok.1
  unfold charge
  rcases Nat.lt_or_ge r.symbol 16 with small|big
  · by_cases one : r.symbol = 1
    · simpa [one,tally,countBits,Mix.fee] using (show flat x 1 ≤ p r.symbol by
        simpa [group,one] using low)
    simp [Mix.fee,tally,one,small]
    simp [group,one,small] at low
    omega
  · have : r.symbol = 16 ∨ r.symbol = 17 ∨ r.symbol = 18 := by omega
    rcases this with a|a|a <;> simp [a,group] at low <;>
      simp [a,tally,Mix.fee,countBits] <;> omega

theorem budget (plan : Plan p prev xs rs) (key : Single p x) :
    (samples rs).fee x ≤ cost p rs := by
  induction plan with
  | empty => simp [samples,Mix.fee]
  | @step _ r _ rs first _ ih =>
    have sum (a b : Mix) : (a.plus b).fee x = a.fee x + b.fee x := by
      simp only [Mix.fee,Mix.plus,Nat.add_mul];omega
    rw [cost_cons,samples,sum]
    exact Nat.add_le_add (weighted key first) ih

end RCompress.Deflate.Screen
