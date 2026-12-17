import RCompress.Algorithms.Reservation.MarkFootprint

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

variable {p : Budget} {v : Nat} {m : Packed}

theorem paid (ok : buildPacked p v = .ok m) :
    m.reads + v = m.high ∧ (replay m).2 = m.high ∧
    m.probes ≤ 2*v-1 ∧ m.probes = v+m.cursor := by
  obtain ⟨s,hit,track,size⟩ := reference ok
  have inside : v < s.rows.size := by omega
  have rel := (link track.ok.valid inside).2
  rw [lastCursor hit] at rel
  have count := probeCount hit
  rw [lastCursor hit] at count
  obtain ⟨xs,best,price,_⟩ := successSpace ok
  refine ⟨?_,?_,?_,?_⟩
  · rw [track.reads,track.high,last,size,Nat.add_sub_cancel,rel,Nat.add_comm]
  · rw [replayEq track size best,price]
  · rw [track.probes];exact count.2
  · rw [track.probes,track.cursor];exact count.1

theorem combined (ok : buildPacked p v = .ok m) :
    m.reads + (replay m).2 = 2*m.high-v ∧
    m.reads + (replay m).2 + m.probes ≤ 2*priceLimit p v + v := by
  obtain ⟨xs,best,fee,_⟩ := successSpace ok
  have cap := billLimit best.1 (Nat.le_refl v)
  have ⟨_,_,_,_⟩ := paid ok
  omega

theorem missCost {e : Miss} (bad : buildPacked p v = .error e) :
    e.stop.probes + e.reads ≤ 2*v-1 + priceLimit p v := by
  obtain ⟨out,_,xs,best,eq⟩ := obstruction bad
  have le := (failure out).2
  rw [eq]
  exact Nat.add_le_add (failedCount out).2 (billLimit best.1 (by omega))

end Marks

end RCompress.LZ.Reservation
