import RCompress.Formats.Deflate.JointBudget
import RCompress.Formats.Gzip.Member
import RCompress.Formats.Zlib

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def gzip (header : Gzip.Header) (r : Request) (x : Flat.Entry) :=
  Gzip.wrap header r.source (write x)

def zlib (preset : Option Bytes) (level : Nat) (r : Request) (x : Flat.Entry) :=
  Zlib.wrap preset level r.source (write x)

variable {r : Request} {m : Method} {x : Flat.Entry} {credit : Nat}
    {header : Gzip.Header} {preset : Option Bytes}

theorem gzip_member (wide : 0 < r.width) (hit : x ∈ r.solutions m)
    (empty : r.history = []) (ok : header.Valid) :
    Gzip.Member r.source (gzip header r x) := by
  have raw := Request.stream wide hit .complete
  rw [empty] at raw
  exact Gzip.wrap_spec ok raw

theorem gzip_roundtrip (wide : 0 < r.width) (hit : x ∈ r.solutions m)
    (empty : r.history = []) (ok : header.Valid) (fit : r.source.length ≤ credit) :
    Gzip.decode credit (gzip header r x) = some r.source :=
  Gzip.decode_iff.mpr ⟨fit,(gzip_member wide hit empty ok).file⟩

theorem zlib_roundtrip (wide : 0 < r.width) (hit : x ∈ r.solutions m)
    (supplied : r.history = preset.getD []) (fit : r.source.length ≤ credit) (level : Nat) :
    Zlib.decode preset credit (zlib preset level r x) = some r.source := by
  have raw := Request.stream wide hit .complete
  rw [supplied] at raw
  exact Zlib.decode_iff.mpr ⟨fit,Zlib.wrap_valid level raw⟩

theorem gzip_size (wide : 0 < r.width) (hit : x ∈ r.solutions m) (header : Gzip.Header) :
    (gzip header r x).length = header.bytes.length + (x.price.1+7)/8 + 8 := by
  simp [gzip,Gzip.wrap,Request.wire_size wide hit];omega

theorem zlib_size (wide : 0 < r.width) (hit : x ∈ r.solutions m) (level : Nat)
    (preset : Option Bytes) :
    (zlib preset level r x).length =
      (x.price.1+7)/8 + (if preset.isSome then 10 else 6) := by
  cases preset <;> simp [zlib,Zlib.wrap,Zlib.dictID,Zlib.Header.bytes,Request.wire_size wide hit] <;> omega

end RCompress.Deflate.JointFixed
