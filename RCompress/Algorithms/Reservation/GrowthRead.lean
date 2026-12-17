import RCompress.Algorithms.Reservation.GrowthInflate

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Raw
open RCompress.Deflate RCompress.Deflate.Dynamic

def inflate (s : Strategy) (batch width k : Nat) (xs : Bytes) : Option Bytes := do
  let (out,tail) ← parse s batch .complete width 32768 [] k xs
  if tail = [] then some out else none

theorem readIff {s : Strategy} {batch width w k : Nat} {rule : Rule} {h xs out tail : Bytes} :
    parse s batch rule width w h k xs = some (out,tail) ↔
    out.length ≤ k ∧ ∃ front, Stream rule w h out front ∧ xs = front++tail := by
  rw [same,stream_iff]

theorem inflateEq (s : Strategy) (batch width k : Nat) (xs : Bytes) :
    inflate s batch width k xs = Deflate.inflate k xs := by
  rw [inflate,same];rfl

theorem exact {s : Strategy} {batch width k : Nat} {xs out : Bytes} :
    inflate s batch width k xs = some out ↔
    out.length ≤ k ∧ Stream .complete 32768 [] out xs := by
  rw [inflateEq,inflate_iff]

end Raw

end Scheduled
end RCompress.LZ.Reservation
