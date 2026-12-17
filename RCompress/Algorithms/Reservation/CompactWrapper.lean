import RCompress.Algorithms.Reservation.CompactInflate
import RCompress.Algorithms.Reservation.GrowthGzip
import RCompress.Algorithms.Reservation.GrowthZlib

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

namespace Archive
open RCompress.Gzip RCompress.Wire

def read (s : Strategy) (batch width k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (_,stream) ← Gzip.readHeader xs
  let (out,r) ← Compact.Deflate.parse s batch .complete width 32768 [] k stream
  let (crc,r) ← readLittle 4 r
  let (size,tail) ← readLittle 4 r
  if crc = CRC.digest4 out ∧ size = isize out then some (out,tail) else none

theorem same (s : Strategy) (batch width k : Nat) (xs : Bytes) :
    read s batch width k xs = Gzip.readMember k xs := by
  simp only [read,Gzip.readMember,Compact.Deflate.same]

theorem member {s : Strategy} {batch width k : Nat} {xs out tail : Bytes} :
    read s batch width k xs = some (out,tail) ↔
    out.length ≤ k ∧ ∃ front, Gzip.Member out front ∧ xs = front++tail := by
  rw [same,Gzip.member_iff]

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

end Archive

namespace WrappedFile
open RCompress.Wire

def read (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    Option (Bytes × Bytes) := do
  let (h,r) ← Zlib.Header.read xs
  let (seed,r) ← Zlib.readSeed dict h.preset r
  let (out,r) ← Compact.Deflate.parse s batch .complete width h.window seed k r
  let (checksum,tail) ← readBig 4 r
  if checksum = Adler.checksum out then some (out,tail) else none

def decode (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    Option Bytes := do
  let (out,tail) ← read s batch width dict k xs
  if tail = [] then some out else none

theorem same (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    read s batch width dict k xs = Zlib.read dict k xs := by
  simp only [read,Zlib.read,Compact.Deflate.same]

theorem decodeEq (s : Strategy) (batch width : Nat) (dict : Option Bytes) (k : Nat) (xs : Bytes) :
    decode s batch width dict k xs = Zlib.decode dict k xs := by
  rw [decode,same];rfl

theorem exact {s : Strategy} {batch width k : Nat} {dict : Option Bytes} {xs out : Bytes} :
    decode s batch width dict k xs = some out ↔ out.length ≤ k ∧ Zlib.Stream dict out xs := by
  rw [decodeEq,Zlib.decode_iff]

end WrappedFile

end Deflate

end RCompress.LZ.Reservation.Compact
