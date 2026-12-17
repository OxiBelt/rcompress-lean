import RCompress.Algorithms.Reservation.ScheduledFile

import RCompress.Formats.Zstd.HTTPGate

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- The transport profile checks the advertised header, even if
    the retained history is much smaller or there is no output. -/
theorem profile {p : Policy} {xs out : Bytes} (s : Strategy)
    (wide : httpMax ≤ p.maxWindow) (k : Nat) :
    Frames.decode s (HTTP.restrict p) k xs = some out ↔
      Frames.decode s p k xs = some out ∧ HTTP.Fits xs := by
  rw [exact,exact,HTTP.streams wide]
  exact and_right_comm

theorem agreesPackets (s : Strategy) (p : Policy) (k : Nat) (parts : List Bytes) :
    Frames.decode s p k parts.flatten = Zstd.Incremental.file p k parts := by
  rw [decodeEq,Zstd.Incremental.file_eq]

theorem boundary (s : Strategy) :
    Frames.decode s http 0 (HTTP.emptyFrame 104) = some [] ∧
    Frames.decode s http 0 (HTTP.emptyFrame 105) = none ∧
    Frames.decode s {http with maxWindow := 9437184} 0 (HTTP.emptyFrame 105) = some [] := by
  simp only [decodeEq]
  exact HTTP.boundary

end Frames

end Scheduled
end RCompress.LZ.Reservation
