import RCompress.Algorithms.Reservation.GrowingWindows

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

/-- Only a live parser can pay for a new ring. Terminal grammar
    and accepted end fill are deliberately distinct observations. -/
inductive Phase
  | unopened
  | live (w : Nat)
  | closed
  deriving Repr, DecidableEq

structure Event where
  phase : Phase
  delivered : Nat
  chunk : Nat
  unread : Nat
  accept : Bool
  deriving Repr, DecidableEq

def phase : State → Phase
  | .start .. => .unopened
  | .done .. => .closed
  | u => .live u.window

def observed {q : Settings} (f : Flow q) : Event :=
  ⟨phase f.state,f.state.stored.delivered,f.out.size,f.suffix.length,f.finish⟩

def referencePhase : Resume.Stage → Phase
  | .start .. => .unopened
  | .head e _ | .payload e .. | .body e .. => .live (capacity e)
  | .done .. => .closed

def reference (n : Nat) (r : Resume.Cursor) : Event :=
  ⟨referencePhase r.stage,n,r.stage.produced-n,r.suffix.length,r.finish.isSome⟩

theorem phaseEq {q : Settings} {sent : Bytes} {c : Buffer.Control} {u : State}
    {s : Resume.Stage} (ok : Mirrors q sent c u s) : phase u = referencePhase s := by
  cases ok <;> rfl

theorem countEq {q : Settings} {sent : Bytes} {f : Flow q} {r : Resume.Cursor}
    (ok : Tracks sent f r) :
    f.state.stored.delivered = sent.length ∧ f.out.size = r.stage.produced-sent.length := by
  have size := ok.1.size
  have sentEq := ok.1.space.2
  rw [Bank.size,sentEq] at size
  change sent.length + f.out.size = _ at size
  exact ⟨sentEq,by omega⟩

end Study

end RCompress.Brotli.Growth
