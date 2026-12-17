import RCompress.Algorithms.Reservation.FrameAllowance

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- Reject an oversized declared output before looking up a
    dictionary. A missing declaration does not imply zero output. -/
def admitted (h : Header) (credit : Nat) := h.content.getD 0 ≤ credit

theorem declared {credit : Nat} {h : Header} {data : Bytes}
    (valid : lengthOK h.content data.length) (fit : data.length ≤ credit) :
    admitted h credit := by
  unfold admitted
  rcases valid with none|yes
  · rw [none];exact Nat.zero_le _
  · rw [yes];exact fit

theorem impossible (p : Policy) {credit : Nat} {h : Header}
    (large : ¬admitted h credit) (bs : List Block) (cs : Option Nat) :
    Zstd.decodeFrame p credit (.standard h bs cs) = none := by
  cases out : Zstd.decodeFrame p credit (.standard h bs cs) with
  | none => rfl
  | some data =>
    obtain ⟨spec,fit⟩ := (frame_exact p _ _ _).mp out
    cases spec with
    | standard _ _ _ len _ => exact False.elim (large (declared len fit))

instance (h : Header) (k : Nat) : Decidable (admitted h k) := by
  unfold admitted
  infer_instance

end Frames

end Scheduled
end RCompress.LZ.Reservation
