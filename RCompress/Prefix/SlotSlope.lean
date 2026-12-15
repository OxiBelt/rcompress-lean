import RCompress.Prefix.MassSubset

namespace RCompress.PrefixCode.Dual

def slots (b d : Nat) := 2^(b-d)

def tax (b price f d : Nat) := f*d + price*slots b d

/-- One positive-width leaf. The multiplier is the price of
    one slot at depth b. There is no move past either boundary. -/
def Stable (b price f d : Nat) :=
  0 < d ∧ d ≤ b ∧ (d = b ∨ price * slots b (d+1) ≤ f) ∧
    (d = 1 ∨ f ≤ price * slots b d)

instance (b price f d : Nat) : Decidable (Stable b price f d) := by
  unfold Stable;infer_instance

variable {b price f d x y : Nat}

theorem mono (b : Nat) (le : x ≤ y) : slots b y ≤ slots b x :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left le b)

theorem twice (low : x < b) :
    slots b x = slots b (x+1) * 2 := by
  rw [slots,show b-x = b-(x+1)+1 by omega,Nat.pow_succ];rfl

theorem increment (low : x < b) (price f : Nat) :
    tax b price f (x+1) + price * slots b (x+1) = tax b price f x + f := by
  rw [tax,tax,twice low,← Nat.mul_assoc,Nat.mul_succ]
  omega

theorem longer (ok : Stable b price f d) (left : d ≤ x) (right : x < b) :
    tax b price f x ≤ tax b price f (x+1) := by
  have lim := ok.2.2.1.resolve_left (by omega)
  have le := Nat.mul_le_mul_left price (mono b (Nat.add_le_add_right left 1))
  have := increment right price f
  omega

theorem shorter (ok : Stable b price f d) (left : 0 < x) (right : x < d) :
    tax b price f (x+1) ≤ tax b price f x := by
  have lim := ok.2.2.2.resolve_left (by omega)
  have le := Nat.mul_le_mul_left price (mono b (x := x+1) right)
  have := increment (Nat.lt_of_lt_of_le right ok.2.1) price f
  omega

end RCompress.PrefixCode.Dual
