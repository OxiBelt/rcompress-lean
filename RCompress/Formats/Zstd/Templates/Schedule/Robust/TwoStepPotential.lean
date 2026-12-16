import RCompress.Formats.Zstd.Templates.Schedule.Robust.CreditGrowth

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- Allowance accumulated before the next non-final commitment. -/
def reserve (cuts c : Nat) :=
  3*((cuts-1)/2) +
    (if c = 0 then 0 else if cuts%2 = 0 then max 5 ((c-1)/2) else (c-1)/2)

theorem step {s t n k : Nat} (lo : s = 0 ∨ 5 ≤ s) (hi : s ≤ 14)
    (low : t = 0 ∨ 5 ≤ t) (high : t ≤ 14) (keep : t = 0 → s = 0)
    (ok : Growth s t n k) (i : Nat) (initial : i = 0 → s = 0) :
    reserve i s+n ≤ k+reserve (i+1) t := by
  unfold Growth at ok
  unfold reserve
  by_cases a : s = 0
  · by_cases b : t = 0
    · rw [ite_eq_left a,ite_eq_left b];omega
    rw [ite_eq_left a,ite_eq_right b]
    split <;> omega
  · have b : t ≠ 0 := fun h => a (keep h)
    rw [ite_eq_right a,ite_eq_right b]
    have started : 0 < i := by omega
    split <;> split <;> omega

theorem warmCounter :
    Growth 14 5 62 63 ∧ 63 + reserve 1 5 < reserve 0 14 + 62 := by
  unfold Growth reserve
  decide +kernel

theorem reserved (s : State) (js : List Job) (b i : Nat)
    (initial : i = 0 → s = none) :
    let q := withLimit s js b
    reserve i (credit s)+q.cost ≤ baseline js+reserve (i+1) (credit (exitState s q.marks)) := by
  let t := exitState s (withLimit s js b).marks
  obtain ⟨a,l,h⟩ := classValue s
  obtain ⟨c,x,y⟩ := classValue t
  have keep (z : credit t = 0) : credit s = 0 := by
    apply a.mpr
    exact Classical.byContradiction (fun e => present s (withLimit s js b).marks e (c.mp z))
  exact step l h x y keep (growth s js b) i (fun z => a.mpr (initial z))

theorem reserveLimit (i : Nat) (s : State) :
    reserve i (credit s) ≤ 6+3*((i-1)/2) := by
  have hi := (classValue s).2.2
  unfold reserve
  split
  · omega
  · split <;> omega

end Robust

end RCompress.Zstd.Templates.Schedule
