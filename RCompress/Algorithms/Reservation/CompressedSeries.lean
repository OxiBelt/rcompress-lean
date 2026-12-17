import RCompress.Algorithms.Reservation.ScheduledSamples
import RCompress.Algorithms.Reservation.ScheduledPlain
import RCompress.Algorithms.Reservation.ScheduledProfile

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- The policy can change at a frame boundary. The interpretation of
    transmitted fields and the supplied dictionaries remains fixed. -/
theorem composed {s t : Strategy} (next : Strategy)
    {p : Policy} {a b xs ys : Bytes} {k l n : Nat}
    (one : Frames.decode s p k xs = some a)
    (two : Frames.decode t p l ys = some b)
    (fits : a.length+b.length ≤ n) (parts : List Bytes) (eq : parts.flatten = xs++ys) :
    Zstd.Incremental.file p n parts = some (a++b) ∧
      Frames.decode next p n (xs++ys) = some (a++b) := by
  rw [← agreesPackets next,eq]
  rw [independent s next] at one
  rw [independent t next] at two
  have ok := join one two fits
  exact ⟨ok,ok⟩

theorem composedShort {s t : Strategy} (next : Strategy)
    {p : Policy} {a b xs ys : Bytes} {k l n : Nat}
    (one : Frames.decode s p k xs = some a)
    (two : Frames.decode t p l ys = some b)
    (small : n < a.length+b.length) :
    Frames.decode next p n (xs++ys) = none := by
  rw [independent s next] at one
  rw [independent t next] at two
  exact insufficient _ (join one two (Nat.le_refl _)) (by rwa [List.length_append])

end Frames

end Scheduled
end RCompress.LZ.Reservation
