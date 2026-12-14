import RCompress.Cost.ForecastMinimum

namespace RCompress.Zstd.Compact.Challenge
open Wire.Observation Literals.Short

def offset (xs : Bytes) : Nat :=
  match note (xs.take 5) with
  | some (h,d) => d+h.packed
  | none => 0

def sites (xs : Bytes) := List.range 5 ++ (List.range 2).map (offset xs + ·)

theorem seven (xs : Bytes) :
    (sites xs).length = 7 ∧ Certificate amount xs (sites xs) := by
  refine ⟨by simp [sites],?_⟩
  intro ys len agree
  obtain ⟨head,tail⟩ := both.mp agree
  have eq := first head
  have last := first (skip tail)
  rw [amount,amount,forecast,forecast,predict,predict]
  simp only [↓reduceIte,List.drop_zero,len,← eq]
  cases hit : note (xs.take 5) with
  | none => rfl
  | some result =>
    obtain ⟨h,d⟩ := result
    rw [offset,hit] at last
    simp only at last
    simp only [last]

theorem exact_decision (xs : Bytes) : Certificate changed xs (sites xs) := by
  intro ys len ok
  rw [changed,changed,(seven xs).2 ys len ok]

end RCompress.Zstd.Compact.Challenge
