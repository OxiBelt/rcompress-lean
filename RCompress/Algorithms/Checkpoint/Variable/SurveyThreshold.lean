import RCompress.Algorithms.Checkpoint.Variable.LengthThreshold
import RCompress.Algorithms.Checkpoint.Variable.CanonicalBase
import RCompress.Algorithms.Checkpoint.StreamOutcome

namespace RCompress.LZ.Checkpoint.Variable
open Credit

variable {p : Limits} {ts : List Token} {k : Nat} {h : Bytes} {f : Fault}

theorem success :
    (decideAll p k ts).reply h.length = none ↔
      Supported p ts ∧ (Credit.bill ts).seed ≤ h.length ∧ (Credit.bill ts).size ≤ k := by
  have obs : (decideAll p k ts).reply h.length = none ↔
      ∃ x, Expands p h ts x ∧ x.length ≤ k := by
    rw [firstFault]
    constructor
    · intro eq
      cases hit : feed p (start p h k) ts with
      | error => simp [hit,response] at eq
      | ok res =>
        obtain ⟨x,last⟩ := res
        obtain ⟨run,le,_⟩ := feed_iff.mp hit
        exact ⟨_,run,le⟩
    · rintro ⟨x,ok,le⟩
      rw [feed_iff.mpr ⟨ok,le,rfl⟩];rfl
  rw [obs,admitted,Fits,Supported]
  grind

theorem failed :
    (decideAll p k ts).reply h.length = some f ↔ feed p (start p h k) ts = .error f := by
  rw [firstFault]
  cases feed p (start p h k) ts <;> simp [response]

theorem responseEq (p : Limits) (r : Nat) (h : Bytes) (k : Nat) (ts : List Token) :
    response (stream p r h k ts) = (decideAll p k ts).reply h.length := by
  rw [firstFault,stream]
  cases feed p (start p h k) ts with
  | error => rfl
  | ok z => obtain ⟨_,_⟩ := z;rfl

theorem failure {r : Nat} (hit : (decideAll p k ts).reply h.length = some f) :
    stream p r h k ts = .error f := by
  rw [stream,failed.mp hit];rfl

end RCompress.LZ.Checkpoint.Variable
