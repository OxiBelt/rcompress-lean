import RCompress.Algorithms.Reservation.GuardedChoice

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

/-- The empty plan still needs a zero marker. A resource refusal can
    accompany either answer to the underlying planning problem. -/
theorem different :
    (∃ e, decidePlan (fixed 2 3 4) ⟨0,100⟩ 2 = .error e) ∧
    (∃ e, decidePlan (fixed 0 0 0) ⟨0,100⟩ 2 = .error e) ∧
    oracle (fixed 2 3 4) 2 = some [2] ∧ oracle (fixed 0 0 0) 2 = none :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩,by decide,by decide⟩

theorem strictGain :
    useMarks (fixed 2 3 4) 2 1 2 = false ∧
    decidePlan (fixed 2 3 4) ⟨1,2⟩ 2 = .ok (some [2]) := by
  refine ⟨by decide,done.mpr ⟨by decide,by decide⟩⟩

theorem obstructionGain :
    useMarks (fixed 1 2 1) 2 1 1 = false ∧
    decidePlan (fixed 1 2 1) ⟨1,1⟩ 2 = .ok none := by
  refine ⟨by decide,done.mpr ⟨by decide,by decide⟩⟩

theorem zero (p : Budget) (q : Resources) :
    decidePlan p q 0 = .ok (some []) ↔ 0 < q.words := by
  rw [done,and_iff_left (correct.mpr (origin p))]
  change (1 ≤ q.words ∧ 0 ≤ q.reads) ↔ _
  omega

end Capped

end Marks

end RCompress.LZ.Reservation
