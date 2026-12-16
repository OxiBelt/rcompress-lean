import RCompress.Formats.Zstd.Templates.Schedule.Robust.PlainCeiling

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- The shared fallback wins exact ties. Thus a zero-score common
    row can never install a speculative table. -/
theorem noSale {f : Profile} {j : Job} {n : Nat} {xs : List Origin}
    (zero : (choose f j n xs).saved = 0) : choose f j n xs = f.common := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (prefer (choose f j n xs) (buy f j n a)).saved = 0 at zero
    rw [selected] at zero
    have old : (choose f j n xs).saved = 0 := by omega
    have no : ¬ (choose f j n xs).saved < (buy f j n a).saved := by omega
    change prefer (choose f j n xs) (buy f j n a) = _
    rw [prefer,ite_eq_right no,ih old]

theorem commonEmpty (js : List Job) (zero : (solve js).common.saved = 0) :
    (solve js).common.marks = [] := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have eq : (solve (j::js)).common = (solve js).common :=
      noSale (f := solve js) (j := j) (n := js.length) (xs := active j) zero
    rw [eq] at zero ⊢
    exact ih zero

theorem unchanged {s : State} {js : List Job} (same : value s js = baseline js) :
    witness s js none = [] := by
  have total := retained s js
  have base : (run s js).base.saved = 0 := by omega
  have zero : (solve (backward s js)).common.saved = 0 := by
    rw [← (correct _).2.2,← forward,← run_eq]
    exact base
  simp only [witness,decisionAt,(correct _).2.2,Profile.best,commonEmpty _ zero]
  rfl

end Robust

end RCompress.Zstd.Templates.Schedule
