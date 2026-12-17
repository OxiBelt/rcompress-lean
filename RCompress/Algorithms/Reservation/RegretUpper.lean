import RCompress.Algorithms.Reservation.RegretDecision

namespace RCompress.LZ.Reservation

namespace Regret

variable {p : Budget} {v : Nat} {xs : List Nat} {c : Curve}

/-- Every terminal optimum itself has regret at most v-1. The
    bound is independent of the magnitude of the cumulative cap. -/
theorem atMost (best : Best p v xs) : Within p v xs (v-1) := by
  induction xs generalizing v with
  | nil =>
    have eq : 0 = v := best.1.1.last
    intro n pos hi
    omega
  | cons y ys ih =>
    have eq : y = v := best.1.1.last
    subst y
    have prev := parentBest best
    have lt := (prior best.1).2.1
    intro n pos hi zs valid
    rw [atDemand]
    split
    next low =>
      have older := ih prev n pos low zs valid
      omega
    next high =>
      have low := increasing prev valid (by omega)
      dsimp only
      omega

theorem upper (ref : Faithful p v c) : possible p c v (v-1) := by
  obtain ⟨zs,best,_⟩ := ref v (Nat.le_refl _)
  exact (decision ref).mpr ⟨_,best.1,atMost best⟩

theorem sharp (v : Nat) (pos : 0 < v) :
    ∃ p : Budget, (∃ xs, Valid p v xs) ∧
      ∀ xs, Valid p v xs → ∀ g, Within p v xs g → v-1 ≤ g := by
  let p : Budget := {
    cap := fun _ => ⟨v,v,v⟩
    monotone := by intros;exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  }
  have direct (x : Nat) (live : 0 < x) (le : x ≤ v) : Valid p x [x] :=
    more (start p) (by simp only [p,Can,Bill.within,List.sum_nil];omega)
  refine ⟨p,⟨_,direct v pos (Nat.le_refl _)⟩,?_⟩
  intro zs ok g within
  cases zs with
  | nil =>
    have eq : 0 = v := ok.1.last
    omega
  | cons y ys =>
    have eq : y = v := ok.1.last
    subst y
    have peak : top ys + v ≤ v := (prior ok).2.2.2.1
    have short := within 1 (by decide) pos _ (direct 1 (by decide) pos)
    rw [atDemand,ite_eq_right (by omega),List.sum_cons,List.sum_nil] at short
    dsimp only at short
    omega

end Regret

end RCompress.LZ.Reservation
