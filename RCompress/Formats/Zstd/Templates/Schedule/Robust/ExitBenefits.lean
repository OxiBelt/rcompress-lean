import RCompress.Formats.Zstd.Templates.Schedule.Robust.BackwardWitness

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- The reduction in the optimal cost of a reverse batch when the
    reverse reader starts with the requested final table. -/
def benefit (s : State) (js : List Job) (t : State) :=
  value none (backward s js)-value t (backward s js)

theorem normalized (s : State) (js : List Job) (t : State) :
    terminal s js t+benefit s js t = value s js+credit t := by
  have eq := terminalQuote t js.reverse s
  have rev := symmetry s js t
  have cold := reverseBase s js
  have cap := terminalRange s js t
  unfold benefit backward
  omega

theorem creditBound (s : State) (js : List Job) (t : State) :
    benefit s js t ≤ credit t := by
  have := normalized s js t
  have := terminalRange s js t
  omega

theorem noBenefit (s : State) (js : List Job) : benefit s js none = 0 := by
  simp [benefit]

variable {s t : State} {ms : List Mark} {n : Nat} {js : List Job}

theorem benefitBound (path : Route s js ms n) :
    value s js + credit (exitState s ms) ≤ n + benefit s js (exitState s ms) := by
  have cap := terminalBound path (exitState s ms)
  rw [self] at cap
  have h := normalized s js (exitState s ms)
  omega

theorem reached (h : Finishes s js t ms) (pos : 0 < benefit s js t) :
    exitState s ms = t ∧
    ∃ n, Route s js ms n ∧ n + benefit s js t = value s js + credit t := by
  obtain ⟨n,run,fee⟩ := h
  have low := (optimalAt _ _).2 _ _ run
  have eq := normalized s js t
  rw [due_eq] at fee
  by_cases hit : exitState s ms = t
  · rw [ite_eq_left hit] at fee
    exact ⟨hit,n,run,by omega⟩
  · rw [ite_eq_right hit] at fee
    omega

end Robust

end RCompress.Zstd.Templates.Schedule
