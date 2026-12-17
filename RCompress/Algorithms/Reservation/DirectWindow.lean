import RCompress.Algorithms.Reservation.DirectRoute
import RCompress.Algorithms.Reservation.RepackCosts
import RCompress.Algorithms.Reservation.ReserveLookup

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

/-- Stable capacity uses the existing ring. Growth uses exactly one
    destination, including the packet's final retained output bytes. -/
def transfer (t : Tape) (y : Nat) :=
  if t.base.cells.size < y then repack t y
  else t.out.foldl Ring.put t.base

def release (c : Control) (t : Tape) : History :=
  let final := destination c t
  ⟨final,transfer t final.bill.held⟩

variable {c : Control} {t : Tape} {plan : List Nat} {w : Nat} {h : Bytes}

theorem verified (ok : Staged c t w plan h) :
    Holds (release c t) w plan h := by
  have ready := (routed ok).1
  have ⟨low,hi,_⟩ := stays ok
  refine ⟨ready,?_⟩
  dsimp only [release,transfer]
  split
  next grew =>
    have good := ok.available
    exact restored ok.tape (by omega)
  next stable =>
    have eq := Nat.le_antisymm low (Nat.le_of_not_gt stable)
    obtain ⟨prior,base,rfl⟩ := ok
    have prev : t.base.Holds (destination c t).bill.held prior := by
      rw [← eq,base.2.capacity]
      exact base.2
    rw [← Array.foldl_toList]
    exact prev.load _

theorem chargeEq (ok : Staged c t w plan h) :
    (release c t).control = (Buffer.commit c t).control := sameControl ok

theorem visible (ok : Staged c t w plan h) :
    (release c t).ring.retained = (Buffer.commit c t).ring.retained ∧
      ∀ d, Buffer.lookup (release c t) d = Buffer.lookup (Buffer.commit c t) d :=
  (verified ok).equal ok.commit

end Batch

end Buffer

end RCompress.LZ.Reservation
