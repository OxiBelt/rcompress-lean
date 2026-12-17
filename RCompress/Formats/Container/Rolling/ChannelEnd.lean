import RCompress.Formats.Container.Rolling.KeepDelivery

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

def Reader.closed (a : Reader) :=
  a.flow.finish && decide (a.claimed = a.flow.state.stored.size)

variable {k : Nat} {a : Reader} {b : Channel}

theorem Linked.closed (ok : Linked k a b) : a.closed = b.closed := by
  rw [Reader.closed,ok.tracks.1.size,ok.count]
  change (a.flow.finish && decide (b.sent = b.cursor.stage.produced)) = _
  have eq := ok.tracks
  generalize a.flow = f at eq ⊢
  obtain ⟨rel,bits⟩ := eq
  rcases f with ⟨c,u,r,live⟩
  rcases b with ⟨⟨s,t⟩,n⟩
  dsimp only at rel bits
  generalize s.buffer.toList = history at rel
  cases rel with
  | done => simp [Flow.finish,Channel.closed,Resume.Stage.produced,bits];rfl
  | _ => rfl

theorem Linked.success (ok : Linked k a b) : a.closed = true ↔ b.Closed := by
  rw [ok.closed,Channel.closed_iff]

theorem Linked.matched (ok : Linked k a b) {input xs : Bytes} {n : Nat} {next : Reader}
    (step : advance a input n = some (next,xs)) :
    ∃ z, Channel.Cut (k+b.sent) b input n z xs ∧ Linked (k-xs.length) next z := by
  have rel := ok.step input n
  rw [step] at rel
  generalize result : Channel.advance (k+b.sent) b input n = out at rel
  cases rel with
  | @some _ pair paired =>
    rcases pair with ⟨z,ys⟩
    obtain ⟨eq,size,link⟩ := paired
    change xs = ys at eq
    subst ys
    exact ⟨z,Channel.advance_iff.mp result,by rw [show xs.length = n from size];exact link⟩

end RCompress.Container.Rolling
