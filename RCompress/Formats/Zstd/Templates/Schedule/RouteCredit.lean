import RCompress.Formats.Zstd.Templates.Schedule.FixedJobs

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def credit : State → Nat
  | none => 0
  | some a => Reduction.bound a

theorem replacement (s t : State) (a : Origin) :
    charge t a ≤ charge s a + credit s := by
  by_cases h : s = some a
  · subst s
    simp only [charge,credit,ite_true,Nat.zero_add]
    split <;> omega
  · rw [charge,charge,ite_eq_right h]
    split <;> omega

theorem move {s : State} {js : List Job} {ms : List Mark} {n : Nat}
    (h : Route s js ms n) (t : State) :
    ∃ k, Route t js ms k ∧ k ≤ n + credit s := by
  induction h with
  | nil => exact ⟨0,.nil _,Nat.zero_le _⟩
  | keep _ ih =>
    obtain ⟨k,path,le⟩ := ih
    exact ⟨_,.keep path,by omega⟩
  | @use s j js ms cost a hit tail _ =>
    have := replacement s t a
    exact ⟨_,.use hit tail,by omega⟩

theorem fourBits (s : State) : credit s < 16 := by
  cases s with
  | none => decide
  | some a => exact Nat.lt_of_le_of_lt (Reduction.runs (Reduction.group a)).2.2.1 (by decide)

end RCompress.Zstd.Templates.Schedule
