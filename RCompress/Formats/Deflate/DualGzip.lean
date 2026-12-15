import RCompress.Cost.AliasPremium
import RCompress.Formats.Deflate.VariantMembers

namespace RCompress.Deflate.Variant.Dual
open LZ Wire

def member (h : Gzip.Header) (out : Bytes) (ts : List Token) :=
  Gzip.wrap h out (encode ts)

variable {h : Gzip.Header} {out : Bytes} {ts : List Token} {k : Nat}

theorem gz_word (header : h.Valid) (body : Expands limits [] ts out) :
    gzip.Word (File .complete) out (member h out ts) := by
  rw [member,Gzip.wrap,List.append_assoc (h.bytes++encode ts)]
  exact .data (a := ⟨32768,[]⟩) ⟨rfl,h,Gzip.header_shape.mpr ⟨header,rfl⟩⟩ (file body)
    (gzip.ends.mpr rfl)

theorem gz_receive (header : h.Valid) (body : Expands limits [] ts out)
    (cap : out.length ≤ k) (rest : Bytes) :
    gzip.check k (member h out ts++rest) = some (out,rest) :=
  Shell.exact.mpr ⟨cap,_,gz_word header body,rfl⟩

theorem gz_exact (header : h.Valid) (body : Expands limits [] ts out)
    (cap : out.length ≤ k) :
    allMembers k (member h out ts) = some out := by
  have ok := gz_word header body
  have ne := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) (min_size ok))
  exact all_iff.mpr ⟨ne,cap,by simpa using Many.join ok Many.empty⟩

theorem gz_strict (header : h.Valid) (body : Expands limits [] ts out)
    (cap : out.length ≤ k) (rest : Bytes) :
    Gzip.readMember k (member h out ts++rest) =
      if switch ts then none else some (out,rest) := by
  split
  next active =>
    have start (xs : Bytes) : Gzip.readHeader (h.bytes++xs) = some (h,xs) :=
      Gzip.read_iff.mpr ⟨header,rfl⟩
    simp only [member,Gzip.wrap,List.append_assoc,Gzip.readMember,start,Option.bind_eq_bind,
      Option.bind_some,rejects (fixed_ready body) active,Option.bind_none]
  next normal =>
    rw [member,encode,ite_eq_right normal]
    exact Gzip.member_iff.mpr ⟨cap,_,Gzip.wrap_spec header (strict_stream body),rfl⟩

end RCompress.Deflate.Variant.Dual
