import RCompress.Algorithms.Reservation.ParentLevels

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

/-- Last ceiling reachable in k events of maximum growth. -/
def edge (s : Shape) : Nat → Nat
  | 0 => 0
  | k+1 => s.high (edge s k)

variable {v k : Nat}

theorem depthIff (s : Shape) (v k : Nat) : depth s v ≤ k ↔ v ≤ edge s k := by
  induction k generalizing v with
  | zero =>
    rw [edge]
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rw [depthZero]
    · rw [depthStep s live];omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rw [depthZero];omega
    · rw [depthStep s live,Nat.succ_le_succ_iff,ih,s.adjoint,edge]

theorem edgeStep (s : Shape) (k : Nat) :
    chain s (edge s (k+1)) = edge s (k+1)::chain s (edge s k) := by
  have pos : 0 < s.high (edge s k) := Nat.lt_of_le_of_lt (Nat.zero_le _) (s.grows _)
  rw [edge,chainStep s pos,upperParent]

theorem depthAt (s : Shape) (k : Nat) : depth s (edge s k) = k := by
  induction k with
  | zero => rw [edge,depthZero]
  | succ k ih =>
    rw [depth,edgeStep,List.length_cons]
    exact congrArg Nat.succ ih

theorem layer (s : Shape) (eq : depth s v = k+1) :
    edge s k < v ∧ v ≤ edge s (k+1) := by
  rw [← depthIff,← Nat.not_le,← depthIff]
  omega

theorem levelLower (s : Shape) (k : Nat) : k ≤ edge s k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [edge];exact Nat.lt_of_le_of_lt ih (s.grows _)

end Levels

end Regret

end RCompress.LZ.Reservation
