import RCompress.Algorithms.Reservation.CompactAggregate
import RCompress.Algorithms.Reservation.PolicyReport

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

def carry (c : Buffer.Control) (b : Bank) (make : Bank → State) : Buffer.Control × State :=
  let a := Compact.release c b.tape
  (a.control,make ⟨⟨a.ring,#[]⟩,b.size,b.recent⟩)

def release (c : Buffer.Control) : State → Buffer.Control × State
  | .start ctx src ext => (c,.start ctx src ext)
  | .head e b => carry c b (.head e)
  | .payload e b f kind => carry c b fun next => .payload e next f kind
  | .body e b f code cats n => carry c b fun next => .body e next f code cats n
  | .done b w => (Buffer.init [],.done (retired b.size) w)

theorem same (c : Buffer.Control) (u : State) :
    Trim.release c u = Growth.deliver c u := by
  cases u <;> simp only [Trim.release,carry,Compact.releaseEq] <;> rfl

variable {q : Settings}

def drain (f : Flow q) : Flow q :=
  let p := Trim.release f.control f.state
  ⟨p.1,p.2,f.suffix,by unfold p;rw [same];exact f.live.deliver⟩

theorem drainEq (f : Flow q) : drain f = f.drain := by
  simp only [drain,same,Flow.drain]

end Trim

end RCompress.Brotli.Growth
