import RCompress.Algorithms.Waves.DownwardSelection
import RCompress.Algorithms.Waves.DirectObjective

namespace RCompress.LZ.Wave.Preference
variable {α : Type} {g : Preference α} {test : α → Bool}

theorem Down.comparisons (closed : Down g test) {x : α} (ok : test x) (ys : List α) :
    g.comparisons x (ys.filter test) ≤ g.comparisons x ys := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [Preference.comparisons]
    split
    next dominates =>
      have yes := closed ((g.yes ..).mp dominates) ok
      rw [List.filter_cons_of_pos yes,Preference.comparisons,ite_eq_left dominates];exact Nat.le_refl _
    next other =>
      by_cases live : test y
      · rw [List.filter_cons_of_pos live,Preference.comparisons,ite_eq_right other]
        exact Nat.add_le_add_left ih _
      · rw [List.filter_cons_of_neg live]
        omega

theorem Down.cost (closed : Down g test) (xs : List α) :
    g.cost (xs.filter test) ≤ g.cost xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases inside : test x
    · rw [List.filter_cons_of_pos inside,Preference.cost,Preference.cost,← closed.prune]
      exact Nat.add_le_add (closed.comparisons inside _) ih
    · rw [List.filter_cons_of_neg inside,Preference.cost];omega

theorem Down.length (closed : Down g test) (xs : List α) :
    (g.prune (xs.filter test)).length ≤ (g.prune xs).length :=
  by rw [← closed.prune];exact List.length_filter_le ..

end RCompress.LZ.Wave.Preference

namespace RCompress.LZ.Wave.Joint

def belowLimit (n : Nat) {σ τ : Type} (x : Row σ τ) := decide (x.code.bits < n)
def finalLimit (n : Nat) {σ τ : Type} (x : Solution σ τ) := decide (x.price.1 < n)

theorem below_closed (n : Nat) (σ τ : Type) [DecidableEq σ] :
    (Row.order σ τ).Down (belowLimit n) :=
  fun le ok => decide_eq_true (Nat.lt_of_le_of_lt le.2.1 (of_decide_eq_true ok))

theorem final_closed (n : Nat) (σ τ : Type) :
    (Solution.order σ τ).Down (finalLimit n) :=
  fun le ok => decide_eq_true (Nat.lt_of_le_of_lt le.1 (of_decide_eq_true ok))

end RCompress.LZ.Wave.Joint
