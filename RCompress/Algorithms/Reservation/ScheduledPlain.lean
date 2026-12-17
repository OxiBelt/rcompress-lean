import RCompress.Algorithms.Reservation.ScheduledProfile

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

theorem plain (s : Strategy) {xs : Bytes} {credit : Nat} (fit : xs.length ≤ credit) :
    Frames.decode s http credit (Zstd.encodePlain xs) = some xs := by
  rw [decodeEq]
  exact Zstd.roundtrip fit

theorem insufficient (s : Strategy) {p : Policy} {wire xs : Bytes}
    {large small : Nat} (valid : Frames.decode s p large wire = some xs)
    (low : small < xs.length) : Frames.decode s p small wire = none := by
  cases out : Frames.decode s p small wire with
  | none => rfl
  | some ys =>
    have ⟨legal,bound⟩ := (exact _ _ _ _ _).mp out
    have lift := (exact s p large wire ys).mpr ⟨legal,Nat.le_trans bound
      (Nat.le_trans (Nat.le_of_lt low) ((exact _ _ _ _ _).mp valid).2)⟩
    cases Option.some.inj (valid.symm.trans lift)
    omega

end Frames

end Scheduled
end RCompress.LZ.Reservation
