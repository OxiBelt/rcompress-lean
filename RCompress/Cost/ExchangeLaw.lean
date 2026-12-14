import RCompress.Cost.BudgetGeometry

namespace RCompress.Brotli.Retention

variable {p : Budget} {a d b k : Nat}

theorem pinned_floor (ok : p.Valid a d) (on : p.movable) : p.window = a :=
  ok.2.2.2 (Bool.and_eq_true_iff.mp on).2

theorem range (p : Budget) (d : Nat) : p.credit d ≤ d := by
  unfold Budget.credit;split <;> omega

theorem feasible (ok : p.Valid a d) (on : p.movable) :
    k ≤ d ∧ p.Fits a d b k ↔ a ≤ b ∧
      (b ≤ a+p.credit d ∨ p.plateau d) ∧ k = d-min (b-a) (p.credit d) := by
  have start := pinned_floor ok on
  have size := ok.2.1
  have clean : p.fixed = false := by simpa using (Bool.and_eq_true_iff.mp on).1
  cases eq : p.words <;>
    simp [Budget.movable,Budget.Fits,start,clean,Budget.plateau,Budget.credit,Words.Fits,Words.movable,eq] at on ⊢
  all_goals omega

theorem conservation (ok : p.Valid a d) (on : p.movable)
    (yes : k ≤ d ∧ p.Fits a d b k) :
    b+k = a+d+(b-(a+p.credit d)) := by
  have choice := (feasible ok on).mp yes
  have := range p d
  omega

theorem rising (ok : p.Valid a d) (on : p.movable) {c m : Nat}
    (left : k ≤ d ∧ p.Fits a d b k) (right : m ≤ d ∧ p.Fits a d c m) (lt : b < c) :
    m < k ↔ b < a+p.credit d := by
  have before := (feasible ok on).mp left
  have after := (feasible ok on).mp right
  have := range p d
  omega

end RCompress.Brotli.Retention
