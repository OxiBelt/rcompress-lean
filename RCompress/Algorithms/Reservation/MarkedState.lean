import RCompress.Algorithms.Reservation.MarkScan
import RCompress.Algorithms.Reservation.ForwardCursor

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

/-- The cumulative number of bit probes is exactly the current
    cursor's price, so they share a register. -/
structure Packed where
  bits : Words
  size : Nat
  high : Nat
  cursor : Nat
  probes : Nat
  reads : Nat
  deriving Repr

def seedState : Packed := ⟨first,1,0,0,0,0⟩

structure Tracks (p : Budget) (s : Plan.State) (m : Packed) : Prop where
  ok : Good p s
  image : Image s.rows m.bits
  size : m.size = s.rows.size
  high : m.high = last s.rows
  cursor : m.cursor = s.cursor
  probes : m.probes = s.probes
  reads : m.reads = fee s.rows s.cursor
  storage : m.bits.size = m.high/64+1

def inspect (p : Budget) (m : Packed) :=
  find p m.bits m.size m.high m.cursor m.reads m.probes m.reads (m.size-m.cursor)

def update (m : Packed) (a : Answer) (reads : Nat) : Packed :=
  let price := a.cost+m.size
  ⟨mark m.bits price,m.size+1,price,a.index,a.probes,reads⟩

variable {p : Budget} {s : Plan.State} {m : Packed}

theorem firstTrack (p : Budget) : Tracks p root seedState :=
  ⟨rootGood _,startImage,rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem inspectEq (track : Tracks p s m) :
    inspect p m = (scan p s,spentThrough s.rows (scan p s).index) := by
  rw [inspect,track.size,track.high,track.cursor,track.probes,track.reads]
  exact findEq track.ok.valid track.image track.ok.inside
    (Nat.add_sub_of_le (Nat.le_of_lt track.ok.inside))

theorem nextTrack (track : Tracks p s m) (hit : (scan p s).index < s.rows.size) :
    Tracks p (record s (scan p s))
      (update m (scan p s) (spentThrough s.rows (scan p s).index)) := by
  let a := scan p s
  have good := Plan.advance track.ok (inspected track.ok) hit
  have new := appendImage track.image a
  have price : last (Plan.append s.rows a) = a.cost+s.rows.size := by
    rw [last,newer,Nat.add_sub_cancel,fee,finalRow]
  have old : last s.rows < a.cost+s.rows.size := by
    have inside := track.ok.inside
    have lower := before good.valid (show s.rows.size-1 < s.rows.size by omega)
      (by dsimp only [record];rw [newer];omega)
    dsimp only [record] at lower
    rwa [fee,fee,priorRow (by omega),finalRow] at lower
  refine ⟨good,?_,?_,?_,rfl,rfl,?_,?_⟩
  · dsimp only [record,update]
    rw [track.size]
    exact new
  · dsimp only [record,update]
    rw [track.size,newer]
  · dsimp only [record,update]
    rw [track.size]
    exact price.symm
  · dsimp only [record,update]
    rw [spentInside hit,fee,fee,priorRow hit]
  · dsimp only [update]
    rw [markedSize,track.storage,track.high,track.size]
    change max (last s.rows/64+1) ((a.cost+s.rows.size)/64+1) = _
    apply Nat.max_eq_right
    omega

end Marks

end RCompress.LZ.Reservation
