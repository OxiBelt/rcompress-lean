import RCompress.Algorithms.Reservation.ScheduledExpansion

import RCompress.Formats.Deflate.LiveRead

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Raw
open RCompress.Deflate RCompress.Deflate.Dynamic

def parse (s : Strategy) (batch : Nat) (rule : Rule) (width w : Nat)
    (h : Bytes) (k : Nat) (input : Bytes) : Option (Bytes × Bytes) :=
  match (Live.tokens rule width input).1 with
  | .done ts tail => (expand s batch (Fused.policy w) h k ts).map (·,tail)
  | _ => none

theorem expands (s : Strategy) (batch : Nat) (e : Tape.Engine) (w : Nat)
    (h : Bytes) (k : Nat) (ts : List Token) :
    expand s batch (Fused.policy w) h k ts = Live.expand e w h k ts := by
  apply Option.ext
  intro out
  rw [expansion,Live.expand_iff]

theorem same (s : Strategy) (batch : Nat) (rule : Rule) (width w : Nat)
    (h : Bytes) (k : Nat) (input : Bytes) :
    parse s batch rule width w h k input = Deflate.readStream rule w h k input := by
  rw [← Live.same rule width Tape.splitEngine,parse,Live.parse]
  cases (Live.tokens rule width input).1 <;> simp only [expands s batch Tape.splitEngine]

end Raw

end Scheduled
end RCompress.LZ.Reservation
