import RCompress.Algorithms.Reservation.IntermediateCommit
import RCompress.Algorithms.Reservation.SeedScheduled
import RCompress.Algorithms.Reservation.TokenGrouping

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

def expand (s : Strategy) (width : Nat) (p : Limits) (h : Bytes) (k : Nat)
    (ts : List Token) : Option Bytes :=
  chunks p (seed s p.window h) k (group width ts)

theorem expandEq (s : Strategy) (width : Nat) (p : Limits) (h : Bytes) (k : Nat)
    (ts : List Token) :
    expand s width p h k ts = bytesOf (feed p (LZ.start p h k) ts) := by
  rw [expand,chunksEq (seeded s _ _),grouping,initEq]

theorem expansion {s : Strategy} {width k : Nat} {h out : Bytes} {p : Limits} {ts : List Token} :
    expand s width p h k ts = some out ↔ Expands p h ts out ∧ out.length ≤ k := by
  rw [expandEq,bytesIff]

theorem independence (s r : Strategy) (width batch : Nat) (p : Limits) (h : Bytes)
    (k : Nat) (ts : List Token) :
    expand s width p h k ts = expand r batch p h k ts := by rw [expandEq,expandEq]

end Scheduled
end RCompress.LZ.Reservation
