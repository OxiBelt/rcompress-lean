import RCompress.Algorithms.Reservation.HistoryStrategies

import RCompress.Formats.Zstd.RingDecode

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- The frame content declaration constrains total output independently
    of the frame's advertised backward-reference window. -/
def allowance (content : Option Nat) (credit : Nat) :=
  min credit (content.getD credit)

theorem cap (content : Option Nat) (credit : Nat) : allowance content credit ≤ credit :=
  Nat.min_le_left ..

theorem accepted {c : Option Nat} {n : Nat} (valid : lengthOK c n) (credit : Nat) :
    n ≤ allowance c credit ↔ n ≤ credit := by
  rcases valid with rfl|rfl <;> simp [allowance,Nat.le_min]

theorem restrict (p : Policy) (credit : Nat) (h : Header) (blocks : List Block)
    (checksum : Option Nat) :
    Zstd.decodeFrame p (allowance h.content credit) (.standard h blocks checksum) =
      Zstd.decodeFrame p credit (.standard h blocks checksum) := by
  apply Option.ext
  intro xs
  rw [frame_exact,frame_exact]
  apply and_congr_right
  intro ok
  cases ok with
  | standard _ _ _ len _ => exact accepted len _

end Frames

end Scheduled
end RCompress.LZ.Reservation
