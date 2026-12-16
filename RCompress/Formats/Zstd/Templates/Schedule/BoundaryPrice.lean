import RCompress.Formats.Zstd.Templates.Schedule.ShiftedMarks
import RCompress.Formats.Zstd.Templates.Schedule.FixedMinimum
import RCompress.Formats.Zstd.Templates.Schedule.ActiveRows

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def decisionAt (s : State) (js : List Job) := ((loop js).view.best s).marks
def value (s : State) (js : List Job) := price (loop js).view s js
def endAt (s : State) (js : List Job) := exitState s (decisionAt s js)

theorem optimalAt (s : State) (js : List Job) :
    Optimum s js (decisionAt s js) (value s js) := by
  rw [decisionAt,value,(correct js).2.2]
  exact solvePrice _ _

theorem advantage (s : State) (js : List Job) :
    value s js ≤ value none js ∧ value none js ≤ value s js + 14 := by
  simp only [value,(correct js).2.2]
  have h := exactCredit s js
  have low : credit s ≤ 14 := by
    cases s with
    | none => decide
    | some a => exact (costBound (a := a) (s := none)).2
  omega

/-- Commit the exact solution for the left batch, then solve the
    suffix with that actual exit state. -/
theorem boundary (s : State) (js ks : List Job) :
    value s (js++ks) ≤ value s js + value (endAt s js) ks ∧
    value s js + value (endAt s js) ks ≤ value s js + value none ks ∧
    value s js + value none ks ≤ value s (js++ks) + 14 := by
  have all := optimalAt s (js++ks)
  have l := optimalAt s js
  have r := optimalAt (endAt s js) ks
  refine ⟨all.2 _ _ (link l.1 r.1),Nat.add_le_add_left (advantage _ ks).1 _,?_⟩
  obtain ⟨a,b,i,j,left,right,_,eq⟩ := separate all.1
  have lb := l.2 _ _ left
  have rb := (optimalAt _ _).2 _ _ right
  have cap := (advantage (exitState s a) ks).2
  omega

end RCompress.Zstd.Templates.Schedule
