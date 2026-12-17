import RCompress.Formats.Container.Rolling.StoredPrefix
import RCompress.Algorithms.Reservation.CompactExamples

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open RCompress.Brotli.Rolling

theorem readOrigin {u v : State} {bs r : Bits}
    (ok : Brotli.Rolling.read u bs = some (v,r)) : origin v = origin u := by
  cases u with
  | start _ _ _ | head _ _ =>
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq;rfl
  | payload e b f kind =>
    cases kind with
    | done =>
      cases ok;exact closeFirst ..
    | metadata _ | raw _ =>
      obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq;rw [closeFirst];rfl
    | coded _ =>
      obtain ⟨⟨⟨_,_⟩,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq;rfl
  | body e b f code cats n => exact bodyFirst ok
  | done => contradiction

theorem driveOrigin (q : Settings) (c : LZ.Reservation.Buffer.Control)
    (u : State) (bs : Bits) (ok : Growth.Live q c u) :
    origin (drive q c u bs ok).state = origin u := by
  rw [drive]
  split
  · rfl
  next v r hit =>
    split
    · rw [driveOrigin,readOrigin hit]
    · rfl
termination_by (q.limit-u.stored.size+bs.length,u.rank)
decreasing_by apply ok.shorter <;> assumption

theorem sameSource {q : Settings} (f : Flow q) (xs : Bytes) :
    origin (Study.receive f xs).state = origin f.state := by
  rw [Study.receiveEq,Flow.feed,driveOrigin]

theorem available (u : State) :
    u.stored.size - u.stored.tape.available = origin u := by
  rw [Bank.size,LZ.Tape.available,origin]
  omega

end RCompress.Container.Rolling
