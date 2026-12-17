import RCompress.Algorithms.Reservation.CompactTokens
import RCompress.Algorithms.Reservation.ScheduledOutcome

import RCompress.Cost.TapeTraffic

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

namespace Survey

/-- History charges at a nonterminal group. The last group does not
    transfer. The caller can still observe all of its returned bytes. -/
structure Row where
  output : Nat
  before : Nat
  after : Nat
  deriving Repr, DecidableEq

def Row.full (r : Row) := if r.before < r.after then r.after else r.output
def Row.compact (r : Row) := min r.full r.after
def Row.peak (r : Row) := if r.before < r.after then r.before+r.after else r.after

def witness (a b : Buffer.History) (out : Bytes) : Row :=
  ⟨out.length,a.ring.cells.size,b.ring.cells.size⟩

def project (w : Nat) (plan : List Nat) (pos : Nat) (ts : List Token) : Row :=
  let n := Tape.output ts
  ⟨n,(atDemand (min w pos) plan).held,(atDemand (min w (pos+n)) plan).held⟩

variable {p : Limits} {a b : Buffer.History} {plan : List Nat}
    {prior out : Bytes} {k left : Nat} {ts : List Token}

theorem entry (ok : Buffer.Holds a p.window plan prior)
    (step : packet p a k ts = .ok (out,b,left)) :
    Buffer.Holds b p.window plan (prior++out) ∧ Tape.output ts = out.length ∧
    witness a b out = project p.window plan prior.length ts ∧
    (witness a b out).full = Buffer.Batch.work a.control.bill b.control.bill out.length ∧
    (witness a b out).compact = Compact.work a.control.bill b.control.bill out.length := by
  rw [packetEq] at step
  have live := (Buffer.Batch.continues ok step).1
  have bytes := Tape.output_eq ((Buffer.Batch.succeeds ok).mp step).1
  have charge := live.charge
  rw [List.length_append] at charge
  refine ⟨live,bytes,?_,?_,?_⟩
  · simp only [witness,project,bytes,ok.size.1,live.size.1,ok.charge,charge]
  · simp only [witness,Row.full,Buffer.Batch.work,ok.size.1,live.size.1]
  · simp only [witness,Row.compact,Row.full,Compact.work,Buffer.Batch.work,ok.size.1,live.size.1]

end Survey

end Deflate

end RCompress.LZ.Reservation.Compact
