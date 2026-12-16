import RCompress.Formats.Zstd.Templates.Schedule.Robust.ParetoPolicies

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- Unless the insurance charge fits, select the cheapest prefix
    with the smaller risk among all minimum-size prefixes. -/
def withLimit (s : State) (js : List Job) (b : Nat) : Report :=
  let l := run s js
  let p := compareExits s js l
  if p.added ≤ b then
    ⟨invert js.length (l.view.best p.decision).marks,estimate l js+p.added,p.limit⟩
  else
    ⟨invert js.length l.base.marks,estimate l js,p.height⟩

theorem refinement (s : State) (js : List Job) (b : Nat) :
    withLimit s js b = constrained s js b := by
  have eq := (onePass s js).2.1
  have peakValue := equalMax (shortlist s js)
  simp only [withLimit,constrained,eq]
  split
  · simp only [decideBatch,eq]
  · rw [peakValue,accurate,run_eq,forward]
    rfl

theorem capped (s : State) (js : List Job) (b : Nat) :
    Restricted s js b (withLimit s js b) := by
  rw [refinement]
  exact restrict s js b

theorem limits (s : State) (js : List Job) (b : Nat) :
    (withLimit s js b).cost ≤ value s js+min b 6 ∧ (withLimit s js b).risk ≤ 14 := by
  have rule := capped s js b
  have small := rule.price
  have risk := rule.best _ _ 14 (optimalAt s js).1 (Nat.le_add_right _ _) (by
    apply risk_iff.mpr
    apply Nat.add_le_add_left
    apply Nat.le_trans (second_le ..)
    apply Nat.le_trans (creditBound ..)
    cases peak (benefit s js) with
    | none => decide
    | some a => exact (costBound (s := none) (a := a)).2)
  refine ⟨?_,risk⟩
  rw [refinement,constrained] at small ⊢
  split
  next yes =>
    rw [ite_eq_left yes] at small
    have high := (reportBounds s js).1
    omega
  · change value s js ≤ _
    exact Nat.le_add_right _ _

end Robust

end RCompress.Zstd.Templates.Schedule
