import RCompress.Formats.Gzip.Member
import RCompress.Formats.Zlib

namespace RCompress.Experiments.Wrappers

/-- Flags FTEXT, FHCRC, FEXTRA, FNAME and FCOMMENT. SI2 is lowercase
    p in the Apollo example corrected by RFC Editor erratum 7517. -/
def metadata : Gzip.Header :=
  { base := ⟨31,1234,0,255⟩
    extra := (Gzip.Subfield.mk 0x41 0x70 [1,2,3]).bytes
    name := [100,97,116,97]
    comment := [97,98,99] }

theorem metadata_valid : metadata.Valid := by
  unfold Gzip.Header.Valid Gzip.Base.Valid Gzip.Extra Gzip.Text
  decide +kernel

def extended (xs : Bytes) := Gzip.wrap metadata xs (Deflate.store xs)

theorem extended_roundtrip (xs : Bytes) : Gzip.decode xs.length (extended xs) = some xs :=
  Gzip.decode_iff.mpr ⟨Nat.le_refl _,(Gzip.wrap_spec metadata_valid (Deflate.store_valid ..)).file⟩

def dictionary : Bytes := [1,2,3,4,5,6,7,8]
def message : Bytes := [5,6,7,8,5,6,7,8]

def seeded := Zlib.wrap (some dictionary) 2 message (Deflate.serializeFixed [.copy 4 8])

theorem seeded_roundtrip : Zlib.decode (some dictionary) 8 seeded = some message := by
  have ok : LZ.Expands Deflate.limits dictionary [.copy 4 8] message :=
    LZ.decode_iff.mp (by decide +kernel)
  have stream := (Deflate.StreamBits.last (Deflate.fixed_block ok .complete true 0)).pack
  exact Zlib.decode_iff.mpr ⟨by decide,Zlib.wrap_valid 2 stream⟩

end RCompress.Experiments.Wrappers
