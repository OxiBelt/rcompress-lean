import RCompress.Algorithms.Reservation.JumpPrices
import RCompress.Algorithms.Reservation.ReserveRelease

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

def destination (c : Control) (t : Tape) := route c t.available

variable {c : Control} {t : Tape} {plan : List Nat} {w : Nat} {h : Bytes}

theorem routed (ok : Staged c t w plan h) :
    Ready (destination c t) w (min w h.length) plan ∧
      Crosses c.bill (destination c t).bill := by
  have ⟨low,high⟩ := ok.available
  have eq : min w h.length = min w t.available := by omega
  rw [eq]
  obtain ⟨prior,old,_⟩ := ok
  have le : min w prior.length ≤ t.available := by
    have used : t.base.used = min w prior.length := old.size.2.2
    rw [Tape.available,used];omega
  exact ⟨ready old.1 _ le,jump old.1 _⟩

theorem sameControl (ok : Staged c t w plan h) :
    destination c t = (Buffer.commit c t).control :=
  Batch.unique (routed ok).1 ok.commit.1

theorem stays (ok : Staged c t w plan h) :
    t.base.cells.size ≤ (destination c t).bill.held ∧
    (destination c t).bill.held ≤ w ∧
    min (destination c t).bill.held t.available = min w h.length := by
  have ⟨ready,more⟩ := routed ok
  have low := more.priced.1
  have eq : t.base.cells.size = c.bill.held := ok.tape.space.1
  have bounds := ready.billEq
  have used := ok.available
  omega

end Batch

end Buffer

end RCompress.LZ.Reservation
