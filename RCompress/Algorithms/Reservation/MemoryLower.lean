import RCompress.Algorithms.Reservation.InversePayment

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p r d v : Nat} {xs : List Nat}

/-- Sum the capacity inequalities over all replacements. This is
    independent of the rule used to choose the predecessor. -/
theorem lower (pos : 0 < d)
    (ok : Valid (ratio h p r d pos) v xs) :
    let a := factor h p d
    a*v ≤ (a-d)*xs.sum + (a+d)*xs.length := by
  induction xs generalizing v with
  | nil =>
    have z : 0 = v := ok.1.last
    simp [← z]
  | cons y ys ih =>
    have eq : y = v := ok.1.last
    subst v
    obtain ⟨prev,can⟩ := prior ok
    have le := squeeze ((charges pos).mp can).2.1
    have small := ih prev
    dsimp only at small ⊢
    rw [Nat.mul_succ,Nat.mul_comm y] at le
    rw [List.sum_cons,List.length_cons,Nat.mul_add (factor h p d-d),Nat.mul_succ,
      Nat.sub_mul (factor h p d) d y]
    omega

theorem both (pos : 0 < d) (room : d ≤ factor h p d)
    (ok : Valid (ratio h p r d pos) v (path h p d v)) :
    let a := factor h p d
    let xs := path h p d v
    (a-d)*xs.sum ≤ a*v ∧ a*v ≤ (a-d)*xs.sum + (a+d)*xs.length :=
  ⟨spent pos room v,lower pos ok⟩

end Inverse

end RCompress.LZ.Reservation
