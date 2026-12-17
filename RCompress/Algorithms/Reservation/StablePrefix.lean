import RCompress.Algorithms.Reservation.PredecessorInterval
import RCompress.Algorithms.Reservation.RecoverSchedule

namespace RCompress.LZ.Reservation

namespace Plan

variable {p : Budget} {v n y : Nat} {xs ys zs : List Nat}

theorem locate (best : Best p v xs) (lo : 0 < n) (hi : n ≤ v) :
    ∃ y ys, Best p y (y::ys) ∧ top ys < n ∧ n ≤ y ∧
      clip n xs = n::ys ∧ atDemand n xs = ⟨y,top ys+y,ys.sum+y⟩ := by
  induction xs generalizing v with
  | nil =>
    have z : 0 = v := best.1.1.last
    omega
  | cons y ys ih =>
    have eq : y = v := best.1.1.last
    subst v
    by_cases small : n ≤ top ys
    · rw [clip,ite_eq_left small,atDemand,ite_eq_left small]
      exact ih (parentBest best) small
    · rw [clip,ite_eq_right small,atDemand,ite_eq_right small]
      exact ⟨y,ys,best,Nat.lt_of_not_ge small,hi,rfl,rfl⟩

/-- An optimal schedule clipped to an earlier ceiling is optimal
    precisely when clipping preserves the optimal parent. -/
theorem reusable (last : Best p v xs) (best : Best p n zs)
    (lo : 0 < n) (hi : n ≤ v) :
    Best p n (clip n xs) ↔ top (clip n xs).tail = top zs.tail := by
  obtain ⟨y,ys,chosen,_,_,eq,_⟩ := locate last lo hi
  rw [eq]
  constructor
  · intro b
    rw [unique b best]
  · intro parents
    cases zs with
    | nil =>
      have z : 0 = n := best.1.1.last
      omega
    | cons z zs =>
      have same : z = n := best.1.1.last
      subst z
      have opt := parentBest chosen
      simp only [List.tail_cons] at parents
      rw [parents] at opt
      rwa [unique opt (parentBest best)]

theorem extra (last : Best p v xs) (best : Best p n (n::zs))
    (pos : 0 < n) (hi : n ≤ v) :
    (n::zs).sum + (top (clip n xs).tail - top zs) ≤ (clip n xs).sum := by
  obtain ⟨y,ys,chosen,_,le,eq,_⟩ := locate last pos hi
  have bill := increasing (parentBest best) (parentBest chosen).1
    (increasingParent best chosen le)
  rw [eq,List.tail_cons,List.sum_cons,List.sum_cons]
  omega

end Plan

end RCompress.LZ.Reservation
