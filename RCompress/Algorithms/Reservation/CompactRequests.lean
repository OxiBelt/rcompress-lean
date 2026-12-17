import RCompress.Algorithms.Reservation.CompactTransfer
import RCompress.Algorithms.Reservation.BatchSaving

namespace RCompress.LZ.Reservation.Compact

/-- A growth initializes its entire new array. Otherwise the actual
    trace is the single-cell suffix fold, with the same cursor as before
    the optimization. -/
def requests (t : Tape) (cap : Nat) :=
  if t.base.cells.size < cap then cap else (trace t.base t.out).length

def work (x y : Bill) (n : Nat) := min (Buffer.Batch.work x y n) y.held

def saved (x y : Bill) (n : Nat) := if x.held < y.held then 0 else n-y.held

theorem priced {c : Buffer.Control} {t : Tape} {w : Nat}
    {plan : List Nat} {h : Bytes} (ok : Buffer.Staged c t w plan h) :
    let y := (Compact.release c t).control.bill
    requests t y.held = work c.bill y t.out.size := by
  have cap := ok.tape.space.1
  have le := (Buffer.Batch.stays ok).1
  intro y
  change t.base.cells.size ≤ y.held at le
  rw [requests,cap,work,Buffer.Batch.work]
  split
  · exact (Nat.min_self _).symm
  next no =>
    rw [(bound ..).1,show t.base.cells.size = y.held by omega]

theorem saving (x y : Bill) (n : Nat) :
    work x y n + saved x y n = Buffer.Batch.work x y n ∧
    work x y n ≤ y.held ∧
    (work x y n < Buffer.Batch.work x y n ↔ y.held ≤ x.held ∧ y.held < n) := by
  unfold work Buffer.Batch.work saved
  split <;> omega

theorem clipped (x y : Bill) (n : Nat) :
    work x y n ≤ Buffer.Batch.writes x y + min n y.held := by
  unfold work Buffer.Batch.work Buffer.Batch.writes Buffer.materialize
  split <;> omega

end RCompress.LZ.Reservation.Compact
