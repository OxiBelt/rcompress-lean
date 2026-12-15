import RCompress.Cost.ForcedSlots
import RCompress.Formats.Deflate.DynamicEncode

namespace RCompress.Deflate.Surplus
open PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

def primary := List.range 14 ++ [284]
def support (merged : Bool) := primary ++ [256] ++ if merged then [] else [285]
def ref (i : Nat) := if i < 14 then i+1 else 15
def scales (i : Nat) := if i < 14 ∨ i = 284 then slots 15 (ref i) else 0
def units (merged : Bool) (i : Nat) :=
  if i = 256 ∨ i = (if merged then 284 else 285) then 1 else 0
def freq (k : Nat) (merged : Bool) (i : Nat) := k*scales i + units merged i

theorem stable {k : Nat} (pos : 0 < k) (merged : Bool) :
    ∀ i ∈ support merged, Stable 15 (2*k) (freq k merged i) (ref i) := by
  intro i _
  by_cases low : i < 14
  · have plain : units merged i = 0 := by
      rw [units,ite_eq_right (by split <;> omega)]
    rw [freq,plain,Nat.add_zero,scales,ite_eq_left (Or.inl low)]
    exact priced (by simp [ref,low]) (by rw [ref,ite_eq_left low];omega) _
  · rw [ref,ite_eq_right low]
    apply rare (by decide)
    have small : scales i ≤ 1 := by
      rw [scales,ref,ite_eq_right low]
      split <;> decide
    have one : units merged i ≤ 1 := by unfold units;grind
    have := Nat.mul_le_mul_left k small
    unfold freq;omega

theorem unique (merged : Bool) : (support merged).Nodup := by cases merged <;> decide +kernel

theorem linear (k : Nat) (merged : Bool) (depths : Nat → Nat) (xs : List Nat) :
    weight (freq k merged) depths xs =
      k*weight scales depths xs + weight (units merged) depths xs := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih =>
    simp only [weight,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,freq,Nat.add_mul,Nat.mul_assoc,Nat.mul_add k]
    omega

end RCompress.Deflate.Surplus
