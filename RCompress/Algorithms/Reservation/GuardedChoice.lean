import RCompress.Algorithms.Reservation.DistinctFailure
import RCompress.Algorithms.Reservation.MarkComparison

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

/-- Use only when a dense fallback is independently provisioned. -/
def retry (p : Budget) (q : Resources) (v : Nat) : Option (List Nat) :=
  match decidePlan p q v with
  | .ok out => out
  | .error _ => Plan.solve p v

theorem retryEq (p : Budget) (q : Resources) (v : Nat) :
    retry p q v = oracle p v := by
  rw [retry]
  split
  next hit => exact (done.mp hit).2.symm
  next => exact Plan.exactSolution p v

variable {p : Budget} {v : Nat} {q : Resources} {e : Refusal}

theorem includesStatic (old : useMarks p v q.words q.reads) :
    Fits p q v := by
  have safe := authorized old
  unfold Fits
  cases out : buildPacked p v with
  | ok m => rw [out] at safe;exact safe
  | error f => rw [out] at safe;exact safe

theorem restartBound (out : decidePlan p q v = .error e) :
    e.used.words ≤ q.words ∧ e.used.reads ≤ q.reads ∧
      match Plan.build p v with
      | .ok s => e.probes+s.probes ≤ 4*v
      | .error f => e.probes+f.probes ≤ 4*v := by
  have prior := (refused out).2
  refine ⟨prior.1.1,prior.1.2,?_⟩
  have bound := prior.2.2.2
  cases hit : Plan.build p v with
  | ok s =>
    have := (probeCount hit).2
    dsimp only
    omega
  | error f =>
    have := (failedCount hit).2
    dsimp only
    omega

end Capped

end Marks

end RCompress.LZ.Reservation
