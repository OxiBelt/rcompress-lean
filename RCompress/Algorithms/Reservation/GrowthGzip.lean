import RCompress.Algorithms.Reservation.GrowthMember

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Members
def many (s : Strategy) (batch width k : Nat) : Nat → Bytes → Option Bytes
  | 0, xs => if xs = [] then some [] else none
  | fuel+1, xs => do
    if xs = [] then some [] else
      let (out,rest) ← read s batch width k xs
      let suffix ← many s batch width (k-out.length) fuel rest
      return out++suffix

def decode (s : Strategy) (batch width k : Nat) (xs : Bytes) :=
  if xs = [] then none else many s batch width k (xs.length/18) xs

theorem manyEq (s : Strategy) (batch width k fuel : Nat) (xs : Bytes) :
    many s batch width k fuel xs = Gzip.readMany k fuel xs := by
  induction fuel generalizing xs k with
  | zero => rfl
  | succ n ih => simp only [many,same,Gzip.readMany,ih]

theorem decodeEq (s : Strategy) (batch width k : Nat) (xs : Bytes) :
    decode s batch width k xs = Gzip.decode k xs := by rw [decode,Gzip.decode,manyEq]

theorem exact {s : Strategy} {batch width k : Nat} {xs out : Bytes} :
    decode s batch width k xs = some out ↔ out.length ≤ k ∧ Gzip.File out xs := by
  rw [decodeEq,Gzip.decode_iff]

theorem roundTrip (s : Strategy) (batch width k : Nat) (xs : Bytes) (room : xs.length ≤ k) :
    decode s batch width k (Gzip.encode xs) = some xs := by
  rw [decodeEq]
  exact Gzip.roundtrip room

end Members

end Scheduled
end RCompress.LZ.Reservation
