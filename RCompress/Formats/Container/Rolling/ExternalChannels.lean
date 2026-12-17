import RCompress.Formats.Container.Rolling.ExtractorAccount

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

variable {k : Nat} {a : Reader} {b : Channel}

/-- Relative to a decoder retaining the complete committed prefix and
    to one storing both history and all outstanding bytes independently. -/
theorem comparisons (ok : Linked k a b) :
    let n := b.cursor.stage.produced
    let claim := b.sent
    let live := a.used+a.held
    live + min claim (n-a.used) = n ∧
      live + min a.used (n-claim) = a.used + (n-claim) ∧
      a.resident + a.held ≤ n + (a.resident-a.used) := by
  have inside := ok.position.2.2
  rw [ok.held]
  dsimp only
  constructor
  · omega
  constructor <;> omega

/-- Holding an entire committed window guarantees no unused slots
    when the required horizon itself has been reached. -/
theorem filled (ok : Linked k a b)
    (sat : a.used = a.flow.state.window) :
    a.resident = a.used ∧
      a.resident + a.held + min b.sent (b.cursor.stage.produced-a.used) =
        b.cursor.stage.produced := by
  have limit := ok.space.2.2.2
  obtain ⟨_,s,related⟩ := a.flow.live.2
  have lower : a.used ≤ a.resident := by
    obtain ⟨cap,valid⟩ := source related
    rw [Reader.resident,valid.space.1]
    exact valid.space.2.2
  have same : a.resident = a.used := by omega
  rw [same]
  exact ⟨rfl,(comparisons ok).1⟩

end RCompress.Container.Rolling
