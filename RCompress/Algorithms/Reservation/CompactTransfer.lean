import RCompress.Algorithms.Reservation.CompactWork
import RCompress.Algorithms.Reservation.BatchAgreement

namespace RCompress.LZ.Reservation.Compact

/-- Only the no-growth branch changes. No temporary array is
    introduced as a replacement for a stable-capacity update. -/
def transfer (t : Tape) (newSize : Nat) :=
  if t.base.cells.size < newSize then Buffer.Batch.repack t newSize
  else Compact.load t.base t.out

def release (c : Buffer.Control) (t : Tape) : Buffer.History :=
  let target := Buffer.Batch.destination c t
  ⟨target,transfer t target.bill.held⟩

def push (a : Buffer.History) (xs : Array UInt8) :=
  release a.control ⟨a.ring,xs⟩

theorem transferEq : transfer = Buffer.Batch.transfer := by
  funext t y
  rw [transfer,Buffer.Batch.transfer,loadEq]

theorem releaseEq : release = Buffer.Batch.release := by
  funext c t
  rw [release,transferEq,Buffer.Batch.release]

theorem pushEq : push = Buffer.Batch.push := by
  funext a x
  rw [push,releaseEq,Buffer.Batch.push]

theorem preserve {a : Buffer.History} {w : Nat} {plan : List Nat} {h : Bytes}
    (ok : Buffer.Holds a w plan h) (packets : Buffer.Batch.Chunks) :
    Buffer.Holds (packets.foldl push a) w plan (h++Buffer.Batch.flatten packets) := by
  rw [pushEq];exact Buffer.Batch.appended ok packets

end RCompress.LZ.Reservation.Compact
