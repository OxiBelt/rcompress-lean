import RCompress.Algorithms.Reservation.FrameRestriction
import RCompress.Algorithms.Reservation.SeedScheduled

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

def ceiling (src : Sources) (credit : Nat) := min src.ceiling credit

theorem bound (src : Sources) (credit : Nat) :
    ceiling src credit ≤ src.window ∧ ceiling src credit ≤ credit ∧
      ceiling src credit ≤ src.ctx.reach 0 := by
  rw [ceiling,← ceiling_eq]
  have := ceiling_bound src
  omega

variable {src : Sources} {credit : Nat} {a : History} {h : Bytes} {plan : List Nat}

theorem enough (ok : Holds a (ceiling src credit) plan h) (used : h.length ≤ credit) :
    (Buffer.stage a).Holds a.control.bill.held h ∧
      Sufficient src (Buffer.stage a) h.length := by
  have cap := src.ctx.monotone (Nat.zero_le h.length)
  rw [← ceiling_eq] at cap
  refine ⟨ok.stage.tape,?_⟩
  have avail := ok.stage.available.1
  unfold ceiling at avail
  unfold Sufficient
  omega

end Frames

end Scheduled
end RCompress.LZ.Reservation
