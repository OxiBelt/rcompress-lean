import RCompress.Algorithms.Checkpoint.Variable.ExactCapacity
import RCompress.Algorithms.Checkpoint.Variable.WidthSurcharge

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def allBits (p : Limits) (r k : Nat) (ts : List Token) :=
  let u := min r p.window
  match decideAll p k ts with
  | .reject => 0
  | .credit d => extra d
  | .allow d => bitCount u ts + if residual u ts ≤ d then extra d else 0

theorem addRejection (n d b : Nat) :
    2^n + extra d ≤ 2^b ↔ n + extra d ≤ b := by
  unfold extra
  split
  · simp [Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  · rw [Nat.add_one_le_iff,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
    rfl

theorem priceBits (p : Limits) (r k : Nat) (ts : List Token) (b : Nat) :
    total p r k ts ≤ 2^b ↔ allBits p r k ts ≤ b := by
  rw [total,allBits]
  cases hit : decideAll p k ts with
  | reject => exact iff_of_true (Nat.two_pow_pos _) (Nat.zero_le _)
  | credit d => simpa using addRejection 0 d b
  | allow d =>
    rw [show d = _ from (consequence hit).2.2]
    dsimp only
    split
    next small => rw [sparseStates small,addRejection]
    next large =>
      rw [Nat.add_zero]
      constructor
      · intro fit
        exact (exactWidth ..).mp (Nat.le_trans (Nat.le_add_right ..) fit)
      · intro wide
        have h := denseRoom (Nat.lt_of_not_ge large)
        have e : extra (Credit.bill ts).seed ≤ 1 := by unfold extra;split <;> omega
        exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left e _) h)
          (Nat.pow_le_pow_right (by decide : 0 < 2) wide)

theorem least (p : Limits) (r k : Nat) (ts : List Token) (b : Nat) :
    Represents p r k ts (2^b) ↔ allBits p r k ts ≤ b := by
  rw [minimum,priceBits]

end RCompress.LZ.Checkpoint.Variable
