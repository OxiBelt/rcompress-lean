import RCompress.Algorithms.Reservation.MarkDecision

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

/-- Every possible entry to the recursion before a terminal check,
    without imposing the final target as a bound. -/
inductive Visit (p : Budget) (q : Resources) : Packed → Prop where
  | start : 0 < q.words → Visit p q seedState
  | more {m : Packed} {a : Answer} {r : Nat} :
    Visit p q m → inspect p m = (a,r) → a.index < m.size →
    Allows q (nextUse m a) → Visit p q (update m a r)

variable {p : Budget} {q : Resources} {m : Packed} {a : Answer} {r : Nat}

theorem reached (live : Visit p q m) :
    (∃ s, Tracks p s m) ∧ Allows q (installed m) := by
  induction live with
  | start yes => exact ⟨⟨_,firstTrack _⟩,initial.mpr yes⟩
  | more _ probe hit paid ih =>
    obtain ⟨⟨s,track⟩,_⟩ := ih
    obtain ⟨next,eq,_⟩ := progress track probe hit
    exact ⟨⟨_,next⟩,by rwa [eq]⟩

theorem everyScan (live : Visit p q m) (probe : inspect p m = (a,r)) :
    m.bits.size ≤ q.words ∧ m.reads ≤ r ∧ r ≤ q.reads ∧
    a.probes ≤ 2*m.size-1 := by
  obtain ⟨⟨s,track⟩,ready⟩ := reached live
  obtain ⟨same,eq,high,work⟩ := events track probe
  refine ⟨ready.1,?_,Nat.le_trans high ready.2,work⟩
  have inside := track.ok.inside
  have before := (inspected track.ok).first
  rw [track.reads,eq,same,spentThrough]
  exact (orderIff track.ok.valid inside (by omega)).mpr (by omega)

theorem finalCheck (live : Visit p q m) (ok : Allows q (required (.ok m))) :
    Allows q (observed (.ok m)) := by
  obtain ⟨⟨s,track⟩,_⟩ := reached live
  have enough := track.ok.inside
  obtain ⟨xs,best,price⟩ := track.ok.valid (s.rows.size-1) (by omega)
  have bill : m.high = xs.sum := by rw [track.high,last,fee,price];rfl
  have hit := replayEq track (by omega : s.rows.size = s.rows.size-1+1) best
  rw [observed,hit]
  rw [required,bill] at ok
  exact ok

end Capped

end Marks

end RCompress.LZ.Reservation
