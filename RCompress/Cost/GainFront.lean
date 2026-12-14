import RCompress.Cost.GainQueries

namespace RCompress.Marginal

def Real (xs : List Nat) (n a : Nat) :=
  ∃ ys : List Nat, ys.Sublist xs ∧ ys.length = n ∧ ys.sum = a

/-- Fewer extra edits and more saved bytes are preferred. -/
def Efficient (xs : List Nat) (n a : Nat) :=
  Real xs n a ∧ ∀ j b, Real xs j b → j ≤ n → a ≤ b → j = n ∧ b = a

variable {xs : List Nat} {n a : Nat}

theorem table (ok : Domain xs) (k : Nat) :
    Real xs (min k (above 0 xs)) (optimum xs k) :=
  ⟨_,(optimal ok k).1,(optimal ok k).2.1,rfl⟩

theorem allowance (ok : Domain xs) {k : Nat} (point : Real xs n a) (le : n ≤ k) :
    a ≤ optimum xs k := by
  obtain ⟨ys,sub,rfl,rfl⟩ := point
  exact (optimal ok k).2.2.2 _ ⟨_,sub,le,rfl⟩

theorem monotone (ok : Domain xs) {i j : Nat} (le : i ≤ j) :
    optimum xs i ≤ optimum xs j :=
  allowance ok (table ok i) (Nat.le_trans (Nat.min_le_left ..) le)

theorem upperCap (ok : Domain xs) (k : Nat) :
    optimum xs (min k (above 0 xs)) = optimum xs k :=
  Nat.le_antisymm (monotone ok (Nat.min_le_left ..)) (allowance ok (table ok k) (Nat.le_refl _))

theorem frontier (ok : Domain xs) :
    Efficient xs n a ↔ n ≤ above 0 xs ∧ a = optimum xs n := by
  constructor
  · rintro ⟨hit,lowest⟩
    have le := allowance ok hit (Nat.le_refl _)
    have eq := lowest _ _ (table ok n) (Nat.min_le_left ..) le
    exact ⟨by omega,eq.2.symm⟩
  · rintro ⟨low,rfl⟩
    have present := table ok n
    rw [Nat.min_eq_left low] at present
    refine ⟨present,?_⟩
    intro j b point le best
    have top := allowance ok point (Nat.le_refl _)
    have eq : j = n := by
      by_cases small : j < n
      · have := strict ok small low;omega
      · omega
    subst j;exact ⟨rfl,by omega⟩

theorem positive (t q : Nat) (xs : List Nat) :
    ∀ i ∈ chosen t q xs, 0 < i := by
  induction xs generalizing q with
  | nil => simp [chosen,select]
  | cons x xs ih =>
    rw [chosen_cons]
    dsimp only
    split
    next live =>
      rw [use,decide_eq_true_eq] at live
      exact List.forall_mem_cons.mpr ⟨by omega,ih _⟩
    next => exact ih _

end RCompress.Marginal
