import RCompress.Cost.AliasPremium
import RCompress.Formats.Deflate.VariantZlib

namespace RCompress.Deflate.Variant.Dual
open LZ Wire

def stream (d : Option Bytes) (level : Nat) (out : Bytes) (ts : List Token) :=
  Zlib.wrap d level out (encode ts)

variable {d : Option Bytes} {out : Bytes} {ts : List Token} {k : Nat}

theorem seed (d : Option Bytes) :
    Zlib.Seed d d.isSome (d.getD []) (Zlib.dictID d) := by
  cases d with
  | none => exact .bare
  | some xs =>
    rw [Zlib.dictID,Adler.checksum_eq]
    exact .dict rfl (beField_iff.mpr ⟨Adler.digest_bound xs,rfl⟩)

theorem zz_word (level : Nat) (body : Expands limits (d.getD []) ts out) :
    (zlib d).Word (File .complete) out (stream d level out ts) :=
  .data (a := ⟨32768,d.getD []⟩) ⟨Zlib.Header.make level d.isSome,_,Zlib.Header.make_valid ..,
    seed d,rfl,rfl⟩ (file body) ((zlib d).ends.mpr rfl)

theorem zz_receive (level : Nat) (body : Expands limits (d.getD []) ts out)
    (cap : out.length ≤ k) (rest : Bytes) :
    (zlib d).check k (stream d level out ts++rest) = some (out,rest) :=
  Shell.exact.mpr ⟨cap,_,zz_word level body,rfl⟩

theorem zz_strict (level : Nat) (body : Expands limits (d.getD []) ts out)
    (cap : out.length ≤ k) (rest : Bytes) :
    Zlib.read d k (stream d level out ts++rest) =
      if switch ts then none else some (out,rest) := by
  split
  next active =>
    have dict (tail : Bytes) :
        Zlib.readSeed d (Zlib.Header.make level d.isSome).preset (Zlib.dictID d++tail) =
          some (d.getD [],tail) :=
      Zlib.seed_iff.mpr ⟨_,seed d,rfl⟩
    simp only [stream,Zlib.wrap,List.append_assoc,Zlib.read,
      Zlib.Header.read_bytes (Zlib.Header.make_valid ..),dict,Option.bind_eq_bind,Option.bind_some,
      rejects (fixed_ready body) active,Option.bind_none]
  next normal =>
    rw [stream,encode,ite_eq_right normal]
    exact Zlib.read_iff.mpr ⟨cap,_,Zlib.wrap_valid _ (strict_stream body),rfl⟩

end RCompress.Deflate.Variant.Dual
