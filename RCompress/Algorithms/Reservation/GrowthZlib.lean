import RCompress.Algorithms.Reservation.GrowthRead

import RCompress.Formats.Zlib

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Wrapped
open RCompress.Wire

def read (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    Option (Bytes × Bytes) := do
  let (h,r) ← Zlib.Header.read xs
  let (seed,r) ← Zlib.readSeed dict h.preset r
  let (out,r) ← Raw.parse s batch .complete width h.window seed k r
  let (checksum,tail) ← readBig 4 r
  if checksum = Adler.checksum out then some (out,tail) else none

def decode (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    Option Bytes := do
  let (out,tail) ← read s batch width dict k xs
  if tail = [] then some out else none

theorem same (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    read s batch width dict k xs = Zlib.read dict k xs := by
  simp only [read,Zlib.read,Raw.same]

theorem decodeEq (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    decode s batch width dict k xs = Zlib.decode dict k xs := by
  rw [decode,same];rfl

theorem exact {s : Strategy} {batch width k : Nat} {dict : Option Bytes} {xs out : Bytes} :
    decode s batch width dict k xs = some out ↔ out.length ≤ k ∧ Zlib.Stream dict out xs := by
  rw [decodeEq,Zlib.decode_iff]

end Wrapped

end Scheduled
end RCompress.LZ.Reservation
