import RCompress.Algorithms.Reservation.CompactCeiling
import RCompress.Algorithms.Reservation.FrameCursor

namespace RCompress.LZ.Reservation.Compact
open RCompress.Zstd RCompress.Zstd.SplitReplay Scheduled.Frames
namespace Zstd

theorem atMost {src : Sources} {limit : Nat} {plan : List Nat} {a : Buffer.History}
    {prior out : Bytes} {k : Nat} {old new : Tracks} {block : Block}
    (state : Live src limit plan a prior k)
    (hit : part src.ctx old prior k block = some (out,new)) :
    let n := out.length
    let gain := Compact.saved a.control.bill (Compact.push a out.toArray).control.bill n
    gain ≤ 1 ∧ (0 < gain →
      src.rule = .rfc ∧ src.dict.isEmpty ∧ 0 < src.window ∧ src.window ≤ 131072 ∧
      n = src.window ∧ a.ring.cells.size = src.window-1) := by
  obtain ⟨spec,fit⟩ := part_iff.mp hit
  have size : out.length ≤ min src.window 131072 := by
    cases spec with
    | raw _ maxSize | coded _ _ _ _ _ maxSize => exact maxSize
  have limitBound := state.room
  have eq := onlyFull state.holds out.toArray
  rw [List.size_toArray] at eq
  dsimp only
  rw [eq]
  split
  next full =>
    unfold ceiling Sources.ceiling at full ⊢
    cases rule : src.rule <;> simp only [rule] at full ⊢
    · cases dict : src.dict.isEmpty <;> simp [dict] at full ⊢ <;> omega
    · omega
  next => simp

end Zstd

end RCompress.LZ.Reservation.Compact
