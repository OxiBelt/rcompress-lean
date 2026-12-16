import RCompress.Formats.Zstd.Templates.Schedule.WorstCase

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Adverse

theorem takeLast (s : State) (h : Nat) :
    Route s (jobs (row h)) [⟨0,240⟩] (h*41+27+charge s 240) := by
  induction h with
  | zero =>
    have eq : jobs (row 0) = [job Tie.xs] := rfl
    rw [eq,jobTie]
    exact .use List.mem_cons_self (.nil _)
  | succ h ih =>
    have eq : jobs (row (h+1)) = job spacer :: jobs (row h) := by
      simp [jobs,row,List.replicate_succ]
    rw [eq,fixed,show (h+1)*41+27+charge s 240 = 41+(h*41+27+charge s 240) by omega]
    exact .keep ih

theorem line (s : State) (h k : Nat) :
    ∃ ms, Route s (jobs (input h (k+1))) ms ((k+1)*(h*41+27)+charge s 240) := by
  induction k generalizing s with
  | zero =>
    rw [show input h 1 = row h by simp [input,batches],Nat.zero_add,Nat.one_mul]
    exact ⟨_,takeLast s h⟩
  | succ k ih =>
    obtain ⟨ms,tail⟩ := ih (some 240)
    have start := takeLast s h
    have whole := link start tail
    have cat : jobs (input h (k+1+1)) = jobs (row h) ++ jobs (input h (k+1)) := by
      simp only [input,batches,List.replicate_succ,List.flatten_cons,jobs,List.map_append]
    have zero : charge (some 240) 240 = 0 := by simp [charge]
    rw [cat,Nat.succ_mul (k+1)]
    rw [zero] at whole
    rw [show (k+1)*(h*41+27)+(h*41+27)+charge s 240 =
      h*41+27+charge s 240+((k+1)*(h*41+27)+0) by omega]
    exact ⟨_,whole⟩

theorem saturation (h k : Nat) :
    bill none (batches h (k+1)) = value none (jobs (input h (k+1))) + 14*k := by
  have eq : (batches h (k+1)).length = k+1 := List.length_replicate
  have cap := (budget none (batches h (k+1))).2.1
  rw [eq,Nat.add_sub_cancel] at cap
  change _ ≤ value none (jobs (input h (k+1))) + 14*k at cap
  obtain ⟨_,proof⟩ := line none h k
  have low := (optimalAt _ _).2 _ _ proof
  rw [show charge none 240 = 14 by decide +kernel] at low
  apply Nat.le_antisymm cap
  rw [misses,unitCost,Nat.mul_add]
  rw [Nat.mul_add] at low
  omega

end Adverse

end RCompress.Zstd.Templates.Schedule
