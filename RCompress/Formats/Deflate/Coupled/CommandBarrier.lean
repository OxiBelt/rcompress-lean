import RCompress.Formats.Deflate.Coupled.CommandLimits

import RCompress.Cost.CompleteFloor

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire PrefixCode

variable {a : Alphabet} {prev : Option Nat} {xs : List Nat} {bs : Bits} {i : Nat}

theorem barrier (ok : Widths a prev xs bs) (live : 0 < width xs i)
    (after : i+3 ≤ xs.length) :
    3 ≤ bs.length ∧ i ≤ 5 + 6*(bs.length-3) + 90*((bs.length-3)/8) := by
  induction ok generalizing i with
  | done => simp at after
  | @step prev v cnt ys code tail run path ih =>
    have n := (command run).2.2.2
    have small := (command run).2.1
    have shortTail := short path
    rw [List.length_append,List.length_replicate] at after
    rw [List.length_append]
    rw [width] at live
    by_cases inside : i < cnt
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt inside,
        Option.getD_some] at live
      have := n live
      omega
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt inside),
        List.length_replicate] at live
      have next := ih live (by omega)
      have work := (gain run).1
      omega

theorem nineteen (ok : Widths a prev xs bs) (live : 0 < width xs i)
    (after : i+3 ≤ xs.length) (late : 186 ≤ i) : 19 ≤ bs.length := by
  have := barrier ok live after
  omega

theorem twoMarks {j : Nat} (ok : Widths a prev xs bs)
    (first : 0 < width xs i) (last : 0 < width xs j) (lt : i < j)
    (after : j+1 < xs.length) :
    3 ≤ bs.length ∧ j ≤ 6 + 6*(bs.length-3) + 90*((bs.length-3)/8) := by
  induction ok generalizing i j with
  | done => simp at after
  | @step prev v cnt ys code tail run path ih =>
    obtain ⟨pos,atLeast,noTwo,small⟩ := command run
    rw [List.length_append,List.length_replicate] at after
    rw [List.length_append]
    rw [width] at first last
    by_cases within : j < cnt
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt within,
        Option.getD_some] at last
      have := small last
      omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt within),
      List.length_replicate] at last
    by_cases early : i < cnt
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate_of_lt early,
        Option.getD_some] at first
      have := small first
      have paid := Dynamic.paid path (i := j-cnt) last (by omega)
      omega
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt early),
        List.length_replicate] at first
      have next := ih first last (by omega) (by omega)
      have work := (gain run).1
      omega

theorem initial {j : Nat} (ok : Widths a prev xs bs) (first : 0 < width xs i)
    (last : 0 < width xs j) (lt : i < j) (late : 187 ≤ j)
    (after : j+1 < xs.length) : 19 ≤ bs.length := by
  have := twoMarks ok first last lt after
  omega

end RCompress.Deflate.Coupled
