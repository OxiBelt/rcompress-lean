import RCompress.Formats.Container.Rolling.ScheduledChannel

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- Bytes to deliver or evict. Never copy the overlap into a second
    queue while it is still accessible in the post-delivery ring. -/
def gather {q : Settings} (f : Flow q) (sent n : Nat) :=
  let range := request sent n (origin f.state) (after f.state)
  fetch f.state.stored.tape f.state.stored.size range.1 range.2

def prepare (a : Reader) (f : Flow a.settings) (n : Nat) :=
  a.pending.issue (gather f a.claimed n) n

variable {k : Nat} {a : Reader} {b : Channel}

theorem Linked.receive (ok : Linked k a b) (input : Bytes) :
    Growth.Tracks b.cursor.stage.buffer.toList (Study.receive a.flow input)
      (b.cursor.feed (k+b.sent) input) := by
  have hit := ok.tracks.feed input
  rw [ok.cap] at hit
  rw [Study.receiveEq]
  exact hit

theorem Linked.carried (ok : Linked k a b) (input : Bytes) :
    let f := Study.receive a.flow input
    let r := b.cursor.feed (k+b.sent) input
    a.pending.view = portion r.stage.buffer.toList b.sent (origin f.state) := by
  have le : origin a.flow.state ≤ b.cursor.stage.buffer.toList.length := by
    rw [origin,ok.tracks.1.space.2]
    omega
  dsimp only
  rw [sameSource,bytes (ok.receive input),portion,List.take_append_of_le_length le]
  exact ok.kept

theorem Linked.served (ok : Linked k a b) (input : Bytes) (n : Nat) :
    let f := Study.receive a.flow input
    let r := b.cursor.feed (k+b.sent) input
    let fresh := prepare a f n
    preview f a.claimed n fresh.1 = r.release b.sent n ∧
    fresh.2.view = portion r.stage.buffer.toList (b.sent+n) (origin (Trim.drain f).state) := by
  intro f r fresh
  have link := ok.receive input
  have data := issue _ (accessible f) (ok.carried input) n
  have addition : gather f a.claimed n =
      portion r.stage.buffer.toList (max b.sent (origin f.state)) (max (after f.state) (b.sent+n)) := by
    rw [gather,ok.count]
    exact availableBefore link (Nat.le_max_right ..) _
  dsimp only [request] at data
  unfold fresh prepare
  rw [addition,data.1,ok.count,releaseEq link,windowEq]
  exact ⟨rfl,data.2⟩

end RCompress.Container.Rolling
