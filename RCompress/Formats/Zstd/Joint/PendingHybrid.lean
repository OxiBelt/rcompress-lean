import RCompress.Formats.Zstd.Joint.PendingBound

namespace RCompress.Zstd.Joined.Pending.Hybrid
open Bands

def samples (i : Nat) (x y : Late) :=
  if i < 73 then List.range (i+1) else points i x y

def compute (i : Nat) (x y : Ledger) : Bool :=
  match Guard.early x y with
  | some b => b
  | none => (samples i x.state y.state).all (compareAt x y)

variable {i : Nat} {x y : Ledger}

theorem same (h : Guard.early x y = none) : x.state.done = y.state.done := by
  by_cases bad : x.state.done = y.state.done
  · exact bad
  simp [Guard.early,bad] at h

theorem correct : compute i x y ↔ Cheaper i x y := by
  unfold compute
  cases h : Guard.early x y with
  | some b => exact Guard.decided h
  | none =>
    simp only [samples]
    split
    · rw [← test_iff,test,same h]
      simp [compareAt]
    · rw [← Bands.correct,Bands.check,same h]
      simp

def guarded : Test := ⟨compute,fun _ _ _ => correct⟩

/-- Price comparisons until the first failure, counting that failure. -/
def visits (x y : Ledger) : List Nat → Nat
  | [] => 0
  | p::ps => if compareAt x y p then 1 + visits x y ps else 1

theorem count (xs : List Nat) : visits x y xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [visits,List.length_cons]
    split <;> omega

def probes (i : Nat) (x y : Ledger) :=
  if (Guard.early x y).isSome then 0
  else visits x y (samples i x.state y.state)

theorem limit (i : Nat) (x y : Ledger) : probes i x y ≤ min (i+1) 73 := by
  unfold probes
  split
  · exact Nat.zero_le _
  apply Nat.le_trans (count _)
  unfold samples
  split
  · rw [List.length_range]
    omega
  · have := Bands.cost i x.state y.state
    omega

def regression : Ledger := ⟨.pending 0 1 65535 false,[],0⟩

set_option maxHeartbeats 1500000 in
theorem repeated : let y := Guard.cheap 23
    Bands.compareAt regression y 0 = true ∧
    Bands.compareAt regression y 1 = false ∧
    probes 73 regression y = 36 := by decide +kernel

end RCompress.Zstd.Joined.Pending.Hybrid
