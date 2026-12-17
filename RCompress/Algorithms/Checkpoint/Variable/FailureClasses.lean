import RCompress.Algorithms.Checkpoint.Variable.PossibleLengths
import RCompress.Algorithms.Checkpoint.Variable.SuccessRank
import RCompress.Algorithms.Checkpoint.CheckpointReplay

namespace RCompress.LZ.Checkpoint.Variable
open Credit

variable {p : Limits} {ts : List Token} {k d r : Nat} {h g : Bytes}

theorem rejectEq (bad : decideAll p k ts = .reject) (r : Nat) (h : Bytes) :
    stream p r h k ts = .error .invalid :=
  failure (by rw [bad];rfl)

theorem creditEq (limited : decideAll p k ts = .credit d) (r : Nat) (h : Bytes) :
    stream p r h k ts = .error (if d ≤ h.length then .outputLimit else .invalid) := by
  apply failure
  rw [limited,Decision.reply]
  split <;> rfl

theorem shortEq (good : decideAll p k ts = .allow d) (miss : h.length < d) (r : Nat) :
    stream p r h k ts = .error .invalid := by
  apply failure
  simp [good,Decision.reply,Nat.not_le_of_gt miss]

theorem apart (good : decideAll p k ts = .allow d)
    (miss : h.length < d) (ok : d ≤ g.length) (r : Nat) :
    stream p r h k ts ≠ stream p r g k ts := by
  intro eq
  have same := congrArg response eq
  rw [responseEq,responseEq,good,Decision.reply,Decision.reply,
    ite_eq_right (Nat.not_le_of_gt miss),ite_eq_left ok] at same
  contradiction

theorem admittedEq (good : decideAll p k ts = .allow d)
    (a : d ≤ h.length) (b : d ≤ g.length) (r : Nat) :
    stream p r h k ts = stream p r g k ts ↔
      label (min r p.window) ts h = label (min r p.window) ts g := by
  obtain ⟨x,run,room⟩ := enjoy good a
  obtain ⟨valid,_,eq⟩ := consequence good
  rw [trim p r h,trim p r g,streamIff run (Nat.min_le_right ..) room]
  exact exactLabel valid (by rwa [← eq]) (by rwa [← eq]) _

end RCompress.LZ.Checkpoint.Variable
