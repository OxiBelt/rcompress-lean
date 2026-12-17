import RCompress.Algorithms.Reservation.CompactFeed

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

variable {q : Settings}

def clip (a : Charge) : Charge := {a with writes := min a.writes a.held}

/-- Only live transfers have ring traffic. Count named writes on the
    exact stable path and every destination slot on growth. -/
def count (u v : State) :=
  match phase u with
  | .live _ => Compact.requests u.stored.tape v.stored.tape.base.cells.size
  | _ => 0

theorem account {w : Nat} {c : Buffer.Control} {sent : Bytes} {h : History} {b : Bank}
    (ok : Aligned q c w sent b h) (fit : b.size ≤ q.limit) :
    Compact.requests b.tape (Growth.flush c b).2.tape.base.cells.size =
      (clip (measured b.tape.base.cells.size (Growth.flush c b).2.tape.base.cells.size
        b.tape.out.size)).writes := by
  rw [(ok.flush fit).reserved.1,ok.reserved.1,billEq]
  have quote := Compact.priced ok.staged
  rw [Compact.releaseEq] at quote
  exact quote

theorem countEq (f : Flow q) :
    Trim.count f.state (drain f).state = (clip (actual f.state f.drain.state)).writes := by
  rw [drainEq]
  obtain ⟨c,u,bs,fit,sent,s,ok⟩ := f
  cases ok with
  | start | done => rfl
  | head good | payload good | body good => exact account good fit

def price (q : Settings) (e : Event) := clip (predict q e)

theorem predicted (f : Flow q) :
    Trim.count f.state (drain f).state = (price q (observed f)).writes := by
  rw [countEq,Study.charged,price]

end Trim

end RCompress.Brotli.Growth
