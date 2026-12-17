import RCompress.Algorithms.Reservation.GuardedWork

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

/-- A fully checked outcome is an optional schedule. Absence of a
    checked outcome reports a resource refusal with partial costs. -/
def decode : Result → Option (List Nat)
  | .ok m => some (replay m).1.reverse
  | .error _ => none

def decidePlan (p : Budget) (q : Resources) (v : Nat) : Except Refusal (Option (List Nat)) :=
  match attempt p q v with
  | .ok result => .ok (decode result)
  | .error refusal => .error refusal

def Fits (p : Budget) (q : Resources) (v : Nat) :=
  Allows q (observed (buildPacked p v))

instance (p : Budget) (q : Resources) (v : Nat) : Decidable (Fits p q v) := by
  unfold Fits
  infer_instance

theorem decodeExact (p : Budget) (v : Nat) :
    decode (buildPacked p v) = oracle p v := by
  rw [← exactPacked,solvePacked]
  cases buildPacked p v <;> rfl

variable {p : Budget} {q : Resources} {v : Nat} {x : Option (List Nat)} {e : Refusal}

theorem done : decidePlan p q v = .ok x ↔ Fits p q v ∧ oracle p v = x := by
  have agree := exactAttempt p q v
  unfold Fits
  rw [decidePlan]
  cases out : attempt p q v with
  | error e =>
    rw [out,answer] at agree
    split at agree
    next => contradiction
    next deny => simp [deny]
  | ok r =>
    rw [out,answer] at agree
    split at agree
    next yes =>
      obtain rfl := Option.some.inj agree
      simp [yes,decodeExact]
    next => contradiction

theorem refused (out : decidePlan p q v = .error e) :
    ¬ Fits p q v ∧ Limited q v e := by
  have bad : ¬ Fits p q v := by
    intro ok
    have eq := done.mpr ⟨ok,rfl⟩
    rw [out] at eq
    contradiction
  rw [decidePlan] at out
  split at out
  next => contradiction
  next hit =>
    cases out
    exact ⟨bad,safeRefusal hit⟩

end Capped

end Marks

end RCompress.LZ.Reservation
