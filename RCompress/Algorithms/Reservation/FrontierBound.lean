import RCompress.Algorithms.Reservation.MarkLimits

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

def priceOf (m : Packed) (a : Answer) := a.cost+m.size

def nextUse (m : Packed) (a : Answer) : Resources :=
  ⟨priceOf m a/64+1,priceOf m a⟩

def stop (m : Packed) (a : Answer) (r : Nat) : Miss :=
  ⟨⟨m.size,a.probes⟩,r,m.bits.size⟩

variable {p : Budget} {m : Packed} {s : Plan.State} {a : Answer} {r : Nat}

theorem events (track : Tracks p s m) (probe : inspect p m = (a,r)) :
    a = scan p s ∧ r = spentThrough s.rows a.index ∧ r ≤ m.high ∧
      a.probes ≤ 2*m.size-1 := by
  rw [inspectEq track,Prod.mk.injEq] at probe
  obtain ⟨rfl,rfl⟩ := probe
  refine ⟨rfl,rfl,?_,?_⟩
  · have pos := track.ok.inside
    rw [track.high,last,spentThrough]
    exact (orderIff track.ok.valid (by omega) (by omega)).mpr (Nat.min_le_left ..)
  · have fact := inspected track.ok
    have work := track.ok.accounting
    have e := fact.bound
    have le := fact.first
    rw [fact.charge,track.size]
    split <;> omega

theorem finish (track : Tracks p s m) (probe : inspect p m = (a,r))
    (endAt : ¬a.index < m.size) : r = m.high := by
  have eq := (events track probe).2.1
  rw [track.size] at endAt
  rw [eq,spentThrough,Nat.min_eq_left (by omega),track.high,last]

theorem progress (track : Tracks p s m) (probe : inspect p m = (a,r))
    (hit : a.index < m.size) :
    Tracks p (record s a) (update m a r) ∧
      installed (update m a r) = nextUse m a ∧ Allows (nextUse m a) (installed m) := by
  obtain ⟨rfl,rfl,_⟩ := events track probe
  rw [track.size] at hit
  have next := nextTrack track hit
  have pos := track.ok.inside
  have more := before next.ok.valid (show s.rows.size-1 < s.rows.size by omega)
    (by dsimp only [record];rw [newer];omega)
  dsimp only [record] at more
  rw [fee,fee,priorRow (by omega),finalRow] at more
  dsimp only at more
  refine ⟨next,?_,?_⟩
  · rw [installed,next.storage]
    rfl
  · rw [installed,track.storage,track.high,last,fee]
    simp only [Allows,nextUse,priceOf,track.size]
    omega

end Capped

end Marks

end RCompress.LZ.Reservation
