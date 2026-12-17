import RCompress.Algorithms.Reservation.GrowthRead

import RCompress.Formats.Gzip.Member

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Members
open RCompress.Gzip RCompress.Wire

def read (s : Strategy) (batch width k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (_,stream) ← Gzip.readHeader xs
  let (out,r) ← Raw.parse s batch .complete width 32768 [] k stream
  let (crc,r) ← readLittle 4 r
  let (size,tail) ← readLittle 4 r
  if crc = CRC.digest4 out ∧ size = isize out then some (out,tail) else none

theorem same (s : Strategy) (batch width k : Nat) (xs : Bytes) :
    read s batch width k xs = Gzip.readMember k xs := by
  simp only [read,Gzip.readMember,Raw.same]

theorem member {s : Strategy} {batch width k : Nat} {xs out tail : Bytes} :
    read s batch width k xs = some (out,tail) ↔
    out.length ≤ k ∧ ∃ front, Gzip.Member out front ∧ xs = front++tail := by
  rw [same,Gzip.member_iff]

end Members

end Scheduled
end RCompress.LZ.Reservation
