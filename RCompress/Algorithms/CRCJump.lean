import RCompress.Algorithms.CRCProduct

namespace RCompress.CRC

/-- Square the image of the top bit, optionally advance one more byte. -/
def multiplier (n : Nat) : Word :=
  if n = 0 then top else
    let a := multiplier (n/2)
    ticks (8*(n%2)) (product a a)
termination_by n
decreasing_by omega

theorem multiplier_eq (n : Nat) : multiplier n = ticks (8*n) top := by
  rw [multiplier]
  split
  next h => subst n;rfl
  next h =>
    dsimp only
    rw [multiplier_eq (n/2),image,← ticks_add,← ticks_add,
      show 8*(n%2)+8*(n/2)+8*(n/2) = 8*n by omega]
termination_by n
decreasing_by omega

def jump (n : Nat) (s : Word) := product (multiplier n) s

theorem jump_eq (n : Nat) (s : Word) : jump n s = ticks (8*n) s := by
  rw [jump,multiplier_eq,image]

theorem reduce (s : Word) (xs ys : Bytes) :
    run s (xs++ys) = jump ys.length (run s xs) ^^^ run 0#32 ys := by
  rw [jump_eq,combine]

theorem stepDelta (s t : Word) (xs : Bytes) :
    run s xs = run t xs ^^^ jump xs.length (s ^^^ t) := by
  have h := delta (s ^^^ t) t xs
  rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,BitVec.xor_comm (ticks ..),← jump_eq] at h
  exact h

/-- Exact product count for multiplier synthesis, excluding application. -/
def levels (n : Nat) :=
  if n = 0 then 0 else 1 + levels (n/2)
termination_by n
decreasing_by omega

theorem levels_iff (n b : Nat) : levels n ≤ b ↔ n < 2^b := by
  induction b generalizing n with
  | zero =>
    rw [levels,Nat.pow_zero]
    split <;> omega
  | succ b ih =>
    rw [levels,Nat.pow_succ]
    split
    next eq => have := Nat.two_pow_pos b;omega
    next ne => have := ih (n/2);omega

theorem smallJump {n : Nat} (hi : n ≤ 258) : levels n ≤ 9 :=
  (levels_iff n 9).mpr (by omega)

end RCompress.CRC
