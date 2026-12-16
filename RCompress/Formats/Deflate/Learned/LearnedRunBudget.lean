import RCompress.Formats.Deflate.Learned.LearnedRunAllGaps

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

def feasible (f : Bool) (w bits budget : Nat) :=
  ∃ p, possible f w p ∧ p.1 ≤ bits ∧ p.2 ≤ budget

def decideRun (f : Bool) (w bits budget : Nat) :=
  let k := 232-bits
  decide (225 ≤ bits ∧ Fits f w k budget)

variable {w : Nat}

theorem monotone (f : Bool) (wide : 0 < w) {j k : Nat} (le : j ≤ k) (cap : k ≤ 7) :
    floor f w j ≤ floor f w k := by
  by_cases unit : w = 1
  · subst w
    rw [single f (Nat.le_trans le cap),single f cap]
    exact Nat.le_refl _
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (growing f (by omega) lt)

theorem threshold (f : Bool) (wide : 0 < w) (bits budget : Nat) :
    feasible f w bits budget ↔
      225 ≤ bits ∧ floor f w (232-bits) ≤ budget := by
  constructor
  · rintro ⟨p,ok,tight,small⟩
    obtain ⟨k,le,eq,under⟩ := dominated wide ok
    exact ⟨by omega,Nat.le_trans (monotone f wide (by omega) le) (Nat.le_trans under.2 small)⟩
  · rintro ⟨low,ok⟩
    exact ⟨_,exists_score f wide (k := 232-bits) (by omega),
      show 232-(232-bits) ≤ bits by omega,ok⟩

theorem decision (f : Bool) (wide : 0 < w) (bits budget : Nat) :
    decideRun f w bits budget ↔ feasible f w bits budget := by
  rw [decideRun,threshold f wide,decide_eq_true_eq,floor_iff wide]

theorem byte_budget (f : Bool) (wide : 0 < w) (bytes budget : Nat) :
    (∃ p, physicalBytes f w p ∧ p.1 ≤ bytes ∧ p.2 ≤ budget) ↔
      29 ≤ bytes ∧ (size f+w-1)/w ≤ budget := by
  have small := (Run.bytes (f := f) (p := (29,floor f w 0)) wide).mpr rfl
  rw [← literal_floor f wide]
  constructor
  · rintro ⟨p,ok,s,h⟩
    obtain ⟨q,live,rfl⟩ := rounded.mp ok
    obtain ⟨k,le,_,under⟩ := dominated wide live
    rw [byte_size wide live] at s
    exact ⟨s,Nat.le_trans (monotone f wide (Nat.zero_le _) le) (Nat.le_trans under.2 h)⟩
  · rintro ⟨a,b⟩
    exact ⟨_,small.1,a,b⟩

end RCompress.Deflate.Learned.Run
