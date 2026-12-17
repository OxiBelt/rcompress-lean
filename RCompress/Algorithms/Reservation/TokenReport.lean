import RCompress.Algorithms.Reservation.TokenMeasurements

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

namespace Survey

/-- Analyze an empty-history DEFLATE body, including the first and
    last token groups, without assigning a charge to the last group. -/
def price (s : Strategy) (batch : Nat) (ts : List Token) :=
  forecast 32768 (s.plan 32768) 0 (group batch ts)

def report (s : Strategy) (batch k : Nat) (ts : List Token) :=
  observed (Fused.policy 32768) (seed s 32768 []) k (group batch ts)

theorem reportEq (s : Strategy) (batch k : Nat) (ts : List Token) :
    report s batch k ts =
      (bytesOf (feed (Fused.policy 32768) (LZ.start (Fused.policy 32768) [] k) ts)).map
        (·,price s batch ts) := by
  have start : Buffer.Holds (seed s 32768 []) (Fused.policy 32768).window (s.plan 32768) [] :=
    seeded s 32768 []
  rw [report,Survey.exact start,← Compact.Deflate.expandEq s batch,Compact.Deflate.expand]
  rfl

theorem substitute {s : Strategy} {batch k : Nat} {ts : List Token}
    {xs : Bytes} {log : List Row} (ok : report s batch k ts = some (xs,log))
    (next : Strategy) (width : Nat) :
    report next width k ts = some (xs,price next width ts) := by
  rw [reportEq] at ok ⊢
  cases folded : bytesOf (feed (Fused.policy 32768) (LZ.start (Fused.policy 32768) [] k) ts)
    <;> simp [folded] at ok ⊢
  exact ok.1

def parse (s : Strategy) (batch width k : Nat) (wire : Bytes) : Option (Bytes × List Row) :=
  match (Live.tokens .complete width wire).1 with
  | .done ts [] => report s batch k ts
  | _ => none

theorem parseEq (s : Strategy) (batch width k : Nat) (wire : Bytes) :
    (Survey.parse s batch width k wire).map Prod.fst = RCompress.Deflate.inflate k wire := by
  rw [← Compact.Deflate.inflateEq s batch width,Compact.Deflate.inflate,Compact.Deflate.parse,
    Survey.parse]
  cases (Live.tokens .complete width wire).1 with
  | done ts tail =>
    cases tail <;> simp only [reportEq,Compact.Deflate.expandEq] <;>
      cases bytesOf (feed (Fused.policy 32768) (LZ.start (Fused.policy 32768) [] k) ts) <;> rfl
  | _ => rfl

end Survey

end Deflate

end RCompress.LZ.Reservation.Compact
