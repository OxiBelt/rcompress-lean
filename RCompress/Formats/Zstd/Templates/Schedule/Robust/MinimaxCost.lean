import RCompress.Formats.Zstd.Templates.Schedule.Robust.TwoThreats

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def premium (f : State → Nat) := credit (peak f) - f (peak f)
def protect (f : State → Nat) := premium f + second f (peak f)
def allowance (f : State → Nat) := min (f (peak f)) (protect f)

variable {s : State} {ms : List Mark} {js : List Job} {n r : Nat}

/-- Any deterministic choice has to leave the largest competing
    benefit exposed, or pay enough to realize that exit itself. -/
theorem floorPrice (path : Route s js ms n) (cap : Within s js ms n r) :
    allowance (benefit s js) ≤ r := by
  have low := (optimalAt _ _).2 _ _ path
  by_cases e : exitState s ms = peak (benefit s js)
  · have paid := benefitBound path
    have other := risk_iff.mp cap
    rw [e] at paid other
    unfold allowance protect premium
    omega
  · have h := (estimate_iff.mpr cap).2 _ e
    unfold allowance
    omega

theorem counter (path : Route s js ms n) (small : r < allowance (benefit s js)) :
    ∃ x : Bytes, x.length ≤ 38 ∧
      value s (js++[job x])+r < n+value (exitState s ms) [job x] := by
  apply Classical.byContradiction
  intro no
  have all : Tests s js ms n r := by
    intro t
    exact Nat.le_of_not_gt (fun too => no ⟨probe t,bounded t,too⟩)
  exact (Nat.not_le_of_gt small) (floorPrice path (tests_iff.mp all))

theorem cap (s : State) (js : List Job) : allowance (benefit s js) ≤ 14 := by
  have c := creditBound s js (peak (benefit s js))
  have lim : ∀ t : State, credit t ≤ 14 := by
    rintro (_|a)
    · decide
    · exact (costBound (s := none) (a := a)).2
  exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans c (lim _))

end Robust

end RCompress.Zstd.Templates.Schedule
