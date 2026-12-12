import RCompress.Formats.Deflate.Packed
import RCompress.Formats.Gzip.Member
import RCompress.Formats.Zlib

namespace RCompress.Deflate.Packed
open LZ

def gzip (slots depth : Nat) (xs : Bytes) := Gzip.wrap {} xs (indexed slots depth [] xs)

def zlib (slots depth : Nat) (preset : Option Bytes) (xs : Bytes) :=
  Zlib.wrap preset 1 xs (indexed slots depth (preset.getD []) xs)

theorem gzip_roundtrip (slots depth : Nat) {xs : Bytes} {k : Nat} (cap : xs.length ≤ k) :
    Gzip.decode k (gzip slots depth xs) = some xs :=
  Gzip.decode_iff.mpr ⟨cap,(Gzip.wrap_spec Gzip.default_valid (indexed_valid ..)).file⟩

theorem zlib_roundtrip (slots depth : Nat) (preset : Option Bytes)
    {xs : Bytes} {k : Nat} (cap : xs.length ≤ k) :
    Zlib.decode preset k (zlib slots depth preset xs) = some xs :=
  Zlib.decode_iff.mpr ⟨cap,Zlib.wrap_valid _ (indexed_valid ..)⟩

def bytesFor (ts : List Token) := ((tallyCost (directCharge fixedPrice 16) ts).bits+17)/8

/-- Use the proven pricing identities to avoid constructing the
    rejected alternative. A tie here uses the stored representation. -/
def tuned (slots depth : Nat) (xs : Bytes) :=
  let ts := Graph.encode limits slots depth [] xs
  if bytesFor ts < xs.length + 5*max 1 ((xs.length+65534)/65535) then block 64 ts
  else store xs

theorem tuned_exact (slots depth : Nat) (xs : Bytes) :
    Stream .complete 32768 [] xs (tuned slots depth xs) ∧
    (tuned slots depth xs).length = min (store xs).length (indexed slots depth [] xs).length := by
  have ok := Graph.encode_spec limits slots depth [] xs
  have len : (indexed slots depth [] xs).length = bytesFor (Graph.encode limits slots depth [] xs) :=
    size _ (fixed_ready ok)
  simp only [tuned,← store_size,← len]
  split
  next short => exact ⟨wire _ ok _,(Nat.min_eq_right (Nat.le_of_lt short)).symm⟩
  next long => exact ⟨store_valid ..,(Nat.min_eq_left (Nat.le_of_not_gt long)).symm⟩

end RCompress.Deflate.Packed
