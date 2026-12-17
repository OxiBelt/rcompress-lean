import RCompress.Formats.Container.Rolling.ChannelEnd

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

def Reader.used (a : Reader) := a.flow.state.stored.tape.base.used
def Reader.resident (a : Reader) := a.flow.state.stored.tape.base.cells.size
def Reader.held (a : Reader) := a.pending.front.length+a.pending.rear.length

variable {k : Nat} {a : Reader} {b : Channel}

theorem Linked.position (ok : Linked k a b) :
    a.flow.state.stored.delivered = b.cursor.stage.produced ∧
    b.cursor.stage.produced ≤ k+b.sent ∧ a.used ≤ b.cursor.stage.produced := by
  have ⟨space,pos⟩ := ok.tracks.1.space
  rw [Array.length_toList,Resume.Stage.size] at pos
  have size := a.flow.live.1
  rw [ok.tracks.1.size,ok.cap] at size
  have le := space.2.2.1
  rw [pos] at le
  exact ⟨pos,size,Nat.le_trans le (Nat.min_le_right ..)⟩

theorem Linked.held (ok : Linked k a b) :
    a.held = b.cursor.stage.produced-a.used-b.sent := by
  have eq : a.held = a.pending.view.length := by simp [Reader.held,Pending.view]
  rw [eq,ok.kept,length,Array.length_toList,Resume.Stage.size,origin,ok.position.1,
    Nat.min_eq_left (by omega)]
  rfl

/-- Exact logical union and separate upper bounds with spare cells.
    External resources, control words and the unread bit suffix are
    deliberately outside these byte counts. -/
theorem Linked.space (ok : Linked k a b) :
    let debt := b.cursor.stage.produced-b.sent
    a.held + a.used = max debt a.used ∧
      a.held ≤ k ∧ a.resident + a.held ≤ max debt a.used + a.used ∧
      a.resident ≤ min a.flow.state.window (k+b.sent) := by
  have ⟨_,fit,inside⟩ := ok.position
  have limits := ok.tracks.1.space.1
  have top : a.resident ≤ a.settings.bound a.flow.state.window := limits.1
  have twice : a.resident ≤ 2*a.used := limits.2.1
  rw [Settings.bound,ok.cap] at top
  rw [ok.held]
  dsimp only
  omega

end RCompress.Container.Rolling
