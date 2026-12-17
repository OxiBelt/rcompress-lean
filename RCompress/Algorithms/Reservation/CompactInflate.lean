import RCompress.Algorithms.Reservation.CompactTokens
import RCompress.Algorithms.Reservation.GrowthRead

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

def batches (p : Limits) (a : Buffer.History) (left : Nat) : List (List Token) → Option Bytes
  | [] => some []
  | ts::rest =>
    if rest.isEmpty then Scheduled.finish p a left ts else
      match packet p a left ts with
      | .error _ => none
      | .ok (out,b,k) => (batches p b k rest).map (out++·)

theorem batchesEq (p : Limits) (a : Buffer.History) (left : Nat)
    (pieces : List (List Token)) : batches p a left pieces = Scheduled.chunks p a left pieces := by
  induction pieces generalizing a left with
  | nil => rfl
  | cons one rest ih =>
    rw [batches,packetEq,Scheduled.chunks]
    split
    · rfl
    · cases Buffer.Batch.decode p a left one with
      | error => rfl
      | ok z => obtain ⟨_,_,_⟩ := z;simp only [ih]

def expand (s : Strategy) (width : Nat) (p : Limits) (h : Bytes)
    (k : Nat) (ts : List Token) : Option Bytes :=
  batches p (seed s p.window h) k (group width ts)

theorem expandEq (s : Strategy) (width : Nat) (p : Limits) (h : Bytes)
    (k : Nat) (ts : List Token) :
    Compact.Deflate.expand s width p h k ts = bytesOf (feed p (LZ.start p h k) ts) := by
  rw [Compact.Deflate.expand,batchesEq,← Scheduled.expandEq s width,Scheduled.expand]

def parse (s : Strategy) (batch : Nat) (rule : Rule) (width w : Nat)
    (h : Bytes) (k : Nat) (input : Bytes) : Option (Bytes × Bytes) :=
  match (Live.tokens rule width input).1 with
  | .done ts tail => (Compact.Deflate.expand s batch (Fused.policy w) h k ts).map (·,tail)
  | _ => none

theorem same (s : Strategy) (batch : Nat) (rule : Rule) (width w : Nat)
    (h : Bytes) (k : Nat) (input : Bytes) :
    parse s batch rule width w h k input = RCompress.Deflate.readStream rule w h k input := by
  rw [← Raw.same s batch rule width w h k input]
  simp only [parse,Raw.parse,Compact.Deflate.expand,Scheduled.expand,batchesEq]
  rfl

def inflate (s : Strategy) (batch width k : Nat) (xs : Bytes) : Option Bytes := do
  let (out,tail) ← parse s batch .complete width 32768 [] k xs
  if tail = [] then some out else none

theorem inflateEq (s : Strategy) (batch width k : Nat) (xs : Bytes) :
    inflate s batch width k xs = RCompress.Deflate.inflate k xs := by
  rw [inflate,same];rfl

end Deflate

end RCompress.LZ.Reservation.Compact
