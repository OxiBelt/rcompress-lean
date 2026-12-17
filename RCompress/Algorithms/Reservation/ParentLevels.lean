import RCompress.Algorithms.Reservation.UnitPredecessors

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

def chain (s : Shape) (v : Nat) : List Nat :=
  if _live : 0 < v then v :: chain s (s.parent v) else []
termination_by v
decreasing_by exact smaller s _live

def depth (s : Shape) (v : Nat) := (chain s v).length

variable {p : Budget} {s : Shape} {v x y : Nat}

theorem chainZero (s : Shape) : chain s 0 = [] := by rw [chain];simp

theorem chainStep (s : Shape) (live : 0 < v) :
    chain s v = v :: chain s (s.parent v) := by rw [chain,dite_eq_left live]

theorem depthZero (s : Shape) : depth s 0 = 0 := by rw [depth,chainZero];rfl

theorem depthStep (s : Shape) (live : 0 < v) :
    depth s v = depth s (s.parent v)+1 := by
  rw [depth,chainStep s live,List.length_cons,depth]

theorem best (ok : Applies p s) (v : Nat) : Best p v (chain s v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rw [chainZero];exact Reservation.origin _
    have lt := smaller s live
    have prev := ih _ lt
    rw [chainStep s live]
    apply earliest prev ((enough ok prev lt).mpr (Nat.le_refl _))
    rintro i low ⟨_,_,permitted⟩
    exact Nat.not_le_of_gt low ((s.adjoint _ _).mpr (ok.bound permitted))

theorem depthMono (s : Shape) (le : x ≤ y) : depth s x ≤ depth s y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    rcases Nat.eq_zero_or_pos x with z|live
    · subst x;rw [depthZero];exact Nat.zero_le _
    have high := Nat.lt_of_lt_of_le live le
    rw [depthStep s live,depthStep s high]
    exact Nat.succ_le_succ (ih _ (smaller s high) (ordered s le))

end Levels

end Regret

end RCompress.LZ.Reservation
