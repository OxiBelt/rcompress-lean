import RCompress.Formats.Deflate.Learned.LearnedBlock
import RCompress.Formats.Gzip.Member
import RCompress.Formats.Zlib

namespace RCompress.Deflate.Learned.Model
open LZ

def gzip (b : Model) (head : Gzip.Header) (ts : List Token) (out : Bytes) :=
  Gzip.wrap head out (b.raw ts)

def zlib (b : Model) (preset : Option Bytes) (level : Nat) (ts : List Token) (out : Bytes) :=
  Zlib.wrap preset level out (b.raw ts)

variable {b : Model} {head : Gzip.Header} {preset : Option Bytes}
    {ts : List Token} {out : Bytes} {cap : Nat}

theorem member (ok : b.Supported ts) (valid : Expands Deflate.limits [] ts out)
    (ready : head.Valid) : Gzip.Member out (b.gzip head ts out) :=
  Gzip.wrap_spec ready (stream ok valid)

theorem gzip_ok (ok : b.Supported ts) (valid : Expands Deflate.limits [] ts out)
    (ready : head.Valid) (space : out.length ≤ cap) :
    Gzip.decode cap (b.gzip head ts out) = some out :=
  Gzip.decode_iff.mpr ⟨space,(member ok valid ready).file⟩

theorem zlib_ok (ok : b.Supported ts) (valid : Expands Deflate.limits (preset.getD []) ts out)
    (level : Nat) (space : out.length ≤ cap) :
    Zlib.decode preset cap (b.zlib preset level ts out) = some out :=
  Zlib.decode_iff.mpr ⟨space,Zlib.wrap_valid level (stream ok valid)⟩

theorem sizes (b : Model) (head : Gzip.Header) (ts : List Token) (out : Bytes)
    (preset : Option Bytes) (level : Nat) :
    (b.gzip head ts out).length = head.bytes.length+(b.raw ts).length+8 ∧
      (b.zlib preset level ts out).length = (b.raw ts).length+(if preset.isSome then 10 else 6) := by
  cases preset <;> simp [gzip,zlib,Gzip.wrap,Zlib.wrap,Zlib.dictID,Zlib.Header.bytes] <;> omega

end RCompress.Deflate.Learned.Model
