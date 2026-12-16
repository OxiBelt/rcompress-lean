import RCompress.Formats.Zstd.Templates.Schedule.Robust.ZeroRisk
import RCompress.Formats.Zstd.Templates.Schedule.TightHorizon

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

open Adverse

theorem rowOnly (h : Nat) :
    ∀ j ∈ jobs (row h), ∀ a ∈ active j, a = 240 := by
  intro j hit a use
  have inside := (active_iff.mp use).2
  simp only [row,jobs,List.mem_map,List.mem_append,List.mem_replicate,List.mem_singleton] at hit
  obtain ⟨x,(⟨_,rfl⟩|rfl),rfl⟩ := hit
  · rw [fixed] at inside;contradiction
  · rw [jobTie] at inside
    exact List.mem_singleton.mp inside

theorem exactExit {s : State} (prior : s = none ∨ s = some 240) (h b : Nat) :
    let js := jobs (row h)
    let q := withLimit s js b
    q.cost = value s js ∧ q.risk = 0 ∧ exitState s q.marks = some 240 := by
  let js := jobs (row h)
  have base : value none js = h*41+41 := (undecided h).1
  have path := takeLast s h
  have hi := (optimalAt _ _).2 _ _ path
  have lo := (advantage s js).2
  have eq : h*41+27+charge s 240 = value s js := by
    change value s js ≤ _ at hi
    rcases prior with rfl|rfl
    · rw [show charge none 240 = 14 by decide +kernel];omega
    · rw [charge,ite_eq_left rfl] at hi ⊢;omega
  rw [eq] at path
  exact perfect path rfl (sole prior (rowOnly h)) b

theorem noRisk {s : State} (prior : s = none ∨ s = some 240) (h k b : Nat) :
    (stream b s (Adverse.batches h k)).risk = 0 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show Adverse.batches h (k+1) = row h :: Adverse.batches h k from List.replicate_succ,stream]
    cases k with
    | zero => rfl
    | succ k =>
      have ne : (Adverse.batches h (k+1)).isEmpty = false := by
        simp [Adverse.batches,List.replicate_succ]
      obtain ⟨_,zero,exit⟩ := exactExit prior h b
      simp only [ne,send,chooseBatch,Bool.false_eq_true,↓reduceIte,zero,exit,Nat.zero_add]
      exact ih (.inr rfl)

end Robust

end RCompress.Zstd.Templates.Schedule
