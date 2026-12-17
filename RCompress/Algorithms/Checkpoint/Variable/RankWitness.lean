import RCompress.Algorithms.Checkpoint.Variable.TotalRank
import RCompress.Algorithms.Checkpoint.Variable.SuccessUnrank

namespace RCompress.LZ.Checkpoint.Variable
open Credit

/-- A realizing source for every integer in the complete response range.
    Use an extra state for short histories whenever they can be rejected. -/
def exampleSource (p : Limits) (r k : Nat) (ts : List Token) (i : Nat) : Bytes :=
  match decideAll p k ts with
  | .reject => []
  | .credit d => if i = 0 then List.replicate d 0 else []
  | .allow _ => if i < capacity (min r p.window) ts then source (min r p.window) ts i else []

variable {p : Limits} {r k i : Nat} {ts : List Token}

theorem realizes (small : i < total p r k ts) :
    rank p r k ts (exampleSource p r k ts i) = i := by
  rw [rank,exampleSource]
  rw [total] at small
  cases hit : decideAll p k ts with
  | reject =>
    rw [hit] at small
    change i < 1 at small
    exact (show i = 0 by omega).symm
  | credit d =>
    rw [hit] at small
    dsimp only [extra] at small
    dsimp only
    by_cases zero : i = 0
    · simp [zero]
    · have pos : 0 < d := by split at small <;> omega
      have one : i = 1 := by split at small <;> omega
      simp [one,Nat.ne_of_gt pos]
  | allow d =>
    rw [hit] at small
    dsimp only [extra] at small
    dsimp only
    by_cases code : i < capacity (min r p.window) ts
    · have low := (sourceSpan code).1
      rw [ite_eq_left code,ite_eq_left (by rwa [(consequence hit).2.2])]
      exact onto code
    · have pos : 0 < d := by split at small <;> omega
      rw [ite_eq_right code,ite_eq_right (by simpa using Nat.not_le_of_gt pos)]
      split at small <;> omega

theorem widthPositive (p : Limits) (r k : Nat) (ts : List Token) : 0 < total p r k ts :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (fits p r k ts [])

end RCompress.LZ.Checkpoint.Variable
