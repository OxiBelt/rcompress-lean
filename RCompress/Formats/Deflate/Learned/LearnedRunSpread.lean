import RCompress.Formats.Deflate.Learned.LearnedRunFloor

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

def lits (m : Nat) := List.replicate m (Token.lit 0)

def spread (w : Nat) : Nat → Nat → List Token
  | 0,m => lits m
  | k+1,m =>
    let first := min m (w-1)
    lits first ++ (.copy 1 10 :: spread w k (m-first))

variable {w : Nat}

theorem push_literals (wide : 0 < w) (a : Carry) (m : Nat) :
    Period.fold w 1 a (lits m) = Direct.jump a w m := by
  induction m with
  | zero => exact (Direct.zero ..).symm
  | succ m ih =>
    rw [lits,List.replicate_succ',Period.fold,List.foldl_append,← lits,Direct.step a wide]
    change Period.token w 1 (Period.fold w 1 a (lits m)) (.lit 0) = _
    rw [ih];rfl

theorem last_literals (wide : 0 < w) (z m : Nat) :
    (Period.fold w 1 ⟨z,1⟩ (lits m)).issued = z + m/w := by
  rw [push_literals wide,Direct.jump]
  dsimp only
  split
  next small => rw [Nat.div_eq_of_lt (by omega : m < w),Nat.add_zero]
  next large =>
    have plus := Nat.add_div_right (m-w) wide
    rw [Nat.sub_add_cancel (by omega : w ≤ m)] at plus
    rw [Direct.charge,show m-(w-1)-1 = m-w by omega]
    dsimp only
    omega

theorem spread_cost (wide : 0 < w) (k m z : Nat) :
    (Period.fold w 1 ⟨z,1⟩ (spread w k m)).issued =
      z+10*k+(m-k*(w-1))/w := by
  induction k generalizing z m with
  | zero =>
    simp only [spread,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    exact last_literals wide z m
  | succ k ih =>
    let l := min m (w-1)
    have left : l ≤ w-1 := Nat.min_le_right ..
    have eq : Period.fold w 1 ⟨z,1⟩ (lits l) = ⟨z,1+l⟩ := by
      rw [push_literals wide,Direct.jump,ite_eq_left left]
    rw [spread,Period.fold,List.foldl_append,List.foldl_cons]
    change (Period.fold w 1 (Period.token w 1 (Period.fold w 1 ⟨z,1⟩ (lits l))
      (.copy 1 10)) (spread w k (m-l))).issued = _
    rw [eq,Run.jump w wide _ (by dsimp only;omega),ih,Nat.succ_mul k]
    have rest : m-l-k*(w-1) = m-(k*(w-1)+(w-1)) := by unfold l;omega
    rw [rest]
    dsimp only
    omega

end RCompress.Deflate.Learned.Run
