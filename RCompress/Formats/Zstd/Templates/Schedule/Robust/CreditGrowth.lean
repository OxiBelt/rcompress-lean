import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitPolicy

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def Growth (prior next cost plain : Nat) :=
  cost < plain ∨ (cost = plain ∧ prior = next) ∨
    2*cost+prior < 2*plain+next

theorem growth (s : State) (js : List Job) (b : Nat) :
    let q := withLimit s js b
    Growth (credit s) (credit (exitState s q.marks)) q.cost (baseline js) := by
  dsimp only
  have cheap := (optimalAt s js).2 _ _ (plain s js)
  rcases branches s js b with ⟨marks,eq⟩|⟨e,hot,pay,terminalCost⟩
  · rw [marks,eq]
    by_cases tie : value s js = baseline js
    · rw [unchanged tie,exitState]
      exact .inr (.inl ⟨tie,rfl⟩)
    · exact .inl (by omega)
  · let f := benefit s js
    rw [e]
    by_cases same : s = peak f
    · have guard := terminalBound (plain s js) s
      rw [exitState,self,Nat.add_zero] at guard
      change _ = terminal s js (peak f) at terminalCost
      rw [← same] at terminalCost
      change Growth (credit s) (credit (peak f)) _ _
      rw [← same]
      unfold Growth;omega
    · have kept := benefitBound (plain s js)
      rw [exitState] at kept
      have old : f s ≤ second f (peak f) :=
        second_iff.mp (Nat.le_refl _) s (Ne.symm same)
      have ceiling := creditBound s js (peak f)
      change value s js + credit s ≤ baseline js + f s at kept
      change f (peak f) ≤ credit (peak f) at ceiling
      change premium f+second f (peak f) < f (peak f) at hot
      change _ = value s js+premium f at pay
      change Growth (credit s) (credit (peak f)) _ _
      unfold premium at hot pay
      exact .inr (.inr (by omega))

theorem classValue (s : State) :
    (credit s = 0 ↔ s = none) ∧ (credit s = 0 ∨ 5 ≤ credit s) ∧ credit s ≤ 14 := by
  cases s with
  | none => simp [credit]
  | some a =>
    have low : 5 ≤ credit (some a) := (Reduction.runs (Reduction.group a)).2.1
    have high : credit (some a) ≤ 14 := (costBound (s := none) (a := a)).2
    exact ⟨by simp;omega,.inr low,high⟩

end Robust

end RCompress.Zstd.Templates.Schedule
