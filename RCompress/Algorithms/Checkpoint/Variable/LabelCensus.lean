import RCompress.Algorithms.Checkpoint.Variable.ExactCapacity
import RCompress.Algorithms.Checkpoint.Variable.ExactWidth

namespace RCompress.LZ.Checkpoint.Variable
open Credit

theorem boundedHistory (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    stream p r (retain p.window h) k ts = stream p r h k ts := by
  have e : start p (retain p.window h) k = start p h k := by
    rw [start,start,shrink (Nat.le_refl _)]
  rw [stream,stream,e]

theorem census (p : Limits) (r k : Nat) (ts : List Token)
    (res : Except Fault (Bytes × State)) :
    (∃ h, stream p r h k ts = res) ↔
      ∃ h : Bytes, h.length ≤ p.window ∧ stream p r h k ts = res := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨retain p.window h,by rw [retain_length];omega,boundedHistory ..⟩
  · rintro ⟨h,_,e⟩
    exact ⟨_,e⟩

theorem boundedLabels (p : Limits) (r k : Nat) (ts : List Token) (i : Nat) :
    i < total p r k ts ↔ ∃ h : Bytes, h.length ≤ p.window ∧ rank p r k ts h = i := by
  constructor
  · intro below
    let h := exampleSource p r k ts i
    refine ⟨retain p.window h,by rw [retain_length];omega,?_⟩
    exact ((rankEq ..).mp (boundedHistory ..)).trans (realizes below)
  · rintro ⟨h,_,rfl⟩
    exact fits ..

end RCompress.LZ.Checkpoint.Variable
