import RCompress.Algorithms.Reservation.RetireBank

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

/-- Instantiate the schedule once, on reading the window field. -/
def enter (q : Settings) (u : State) (c : Buffer.Control) (v : State) :=
  match u with
  | .start .. => Buffer.init (q.plan v.window)
  | _ => c

inductive Mirrors (q : Settings) :
    Bytes → Buffer.Control → State → Resume.Stage → Prop where
  | start {ctx src ext} :
      Mirrors q [] (Buffer.init []) (.start ctx src ext) (.start ctx src ext)
  | head {sent c e b h} : Aligned q c (capacity e) sent b h →
      Mirrors q sent c (.head e b) (.head e h)
  | payload {sent c e b h f k} : Aligned q c (capacity e) sent b h →
      Mirrors q sent c (.payload e b f k) (.payload e h f k)
  | body {sent c e b h f code cats n} : Aligned q c (capacity e) sent b h →
      Mirrors q sent c (.body e b f code cats n) (.body e h f code cats n)
  | done {sent c b w h} : Complete q w sent c b h →
      Mirrors q sent c (.done b w) (.done h)

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}

theorem Mirrors.close (ok : Aligned q c (capacity e) sent b h) (last : Bool) :
    Mirrors q sent c (Rolling.close e b last) (Resume.after e h last) := by
  cases last
  · exact .head ok
  · exact .done (.live ok)

theorem Mirrors.size (ok : Mirrors q sent c u s) : u.stored.size = s.produced := by
  cases ok with
  | start => rfl
  | head h | payload h | body h | done h => exact h.size

theorem Mirrors.demand (ok : Mirrors q sent c u s) : u.demand = s.demand := by
  cases ok with
  | start => rfl
  | head h | done h => exact h.size
  | payload h | body h => exact congrArg (· + _) h.size

theorem Mirrors.rank (ok : Mirrors q sent c u s) : u.rank = s.rank := by cases ok <;> rfl

theorem demandCovers (u : State) : u.stored.size ≤ u.demand := by
  cases u <;> simp [State.stored,State.demand,Bank.size]

end RCompress.Brotli.Growth
