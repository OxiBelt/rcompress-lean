import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitBenefits

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- Regret compares committing this prefix and solving the future
    exactly with one oracle which knows the entire sequence. -/
def Within (s : State) (js : List Job) (ms : List Mark) (n r : Nat) :=
  ∀ ks, n+value (exitState s ms) ks ≤ value s (js++ks)+r

def Tests (s : State) (js : List Job) (ms : List Mark) (n r : Nat) :=
  ∀ t, n+value (exitState s ms) [gate t] ≤ value s (js++[gate t])+r

def Estimate (s : State) (js : List Job) (ms : List Mark) (n r : Nat) :=
  n ≤ value s js+r ∧ ∀ t, exitState s ms ≠ t → n+benefit s js t ≤ value s js+r

variable {s : State} {ms : List Mark} {js : List Job} {n r : Nat}

theorem necessary (tests : Tests s js ms n r) : Estimate s js ms n r := by
  constructor
  · have h := tests none
    rw [one,due,terminalQuote,free] at h
    omega
  · intro t ne
    have h := tests t
    rw [one,due_eq,ite_eq_right ne,terminalQuote] at h
    have := normalized s js t
    omega

theorem sufficient (estimate : Estimate s js ms n r) : Within s js ms n r := by
  intro ks
  obtain ⟨other,m,path,eq,_⟩ := splitBest s js ks
  have low := (optimalAt _ _).2 _ _ path
  rw [eq]
  by_cases e : exitState s ms = exitState s other
  · have := estimate.1
    rw [e]
    omega
  · have b := estimate.2 _ e
    have d := transferValue (exitState s ms) (exitState s other) ks
    rw [due_eq,ite_eq_right e] at d
    have := benefitBound path
    omega

theorem tests_iff : Tests s js ms n r ↔ Within s js ms n r :=
  ⟨fun h => sufficient (necessary h),fun h t => h [gate t]⟩

theorem estimate_iff : Estimate s js ms n r ↔ Within s js ms n r :=
  ⟨sufficient,fun h => necessary (tests_iff.mpr h)⟩

end Robust

end RCompress.Zstd.Templates.Schedule
