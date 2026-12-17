import RCompress.Algorithms.Checkpoint.Variable.DirectPacket
import RCompress.Algorithms.Checkpoint.Variable.FailureClasses

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def save (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) : Packet :=
  match decideAll p k ts with
  | .reject => ⟨false,[]⟩
  | .credit d => ⟨decide (h.length < d),[]⟩
  | .allow d => emit (min r p.window) ts d h

def deliver (p : Limits) (r k : Nat) (ts : List Token) (z : Packet) :
    Except Fault (Bytes × State) :=
  match decideAll p k ts with
  | .reject => .error .invalid
  | .credit _ => .error (if z.tagged then .invalid else .outputLimit)
  | .allow d =>
    match fetch (min r p.window) ts d z with
    | none => .error .invalid
    | some g => stream p r g k ts

theorem saveEq (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    deliver p r k ts (save p r k ts h) = stream p r h k ts := by
  rw [deliver,save]
  cases hit : decideAll p k ts with
  | reject => exact (rejectEq hit ..).symm
  | credit d =>
    rw [creditEq hit]
    by_cases low : d ≤ h.length
    · simp [low,Nat.not_lt_of_ge low]
    · simp [low,Nat.lt_of_not_ge low]
  | allow d =>
    dsimp only
    by_cases a : d ≤ h.length
    · obtain ⟨x,run,room⟩ := enjoy hit a
      obtain ⟨valid,_,rfl⟩ := consequence hit
      obtain ⟨g,decode,obs⟩ := packetOutcome valid a (min r p.window)
      rw [decode]
      dsimp only
      rw [trim p r g,trim p r h]
      exact ((streamIff run (Nat.min_le_right ..) room).mpr obs).symm
    · rw [missing (Nat.lt_of_not_ge a),shortEq hit (Nat.lt_of_not_ge a)]

end RCompress.LZ.Checkpoint.Variable
