import RCompress.Algorithms.Reservation.ScheduledPlain

import RCompress.Formats.Zstd.GroupStream

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

theorem encoded (s : Strategy) (encoder : Group.Engine) (size : Nat) (rule : WindowRule)
    {xs : Bytes} {credit : Nat} (fit : xs.length ≤ credit) :
    Frames.decode s (Group.profile rule) credit (Group.frame encoder size xs) = some xs := by
  rw [decodeEq]
  exact Group.roundtrip encoder size rule fit

theorem short (s : Strategy) (encoder : Group.Engine) (size : Nat) (rule : WindowRule)
    {xs : Bytes} {credit : Nat} (low : credit < xs.length) :
    Frames.decode s (Group.profile rule) credit (Group.frame encoder size xs) = none :=
  insufficient s (encoded s encoder size rule (Nat.le_refl _)) low

end Frames

end Scheduled
end RCompress.LZ.Reservation
