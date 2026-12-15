import RCompress.Formats.Deflate.DualWrappers

namespace RCompress.Deflate.Variant.Dual
open LZ Wire

variable {ts : List Token}

theorem mode_cost (valid : Ready fixedLL fixedD ts) :
    (encode ts).length ≤ (strict ts).length ∧
    (switch ts = true ↔ (encode ts).length < (strict ts).length) := by
  rw [size valid]
  exact ⟨strict_bound valid,by simp [switch]⟩

theorem gz_cost (h : Gzip.Header) (out : Bytes) (ts : List Token) :
    (member h out ts).length + (strict ts).length =
      (Gzip.wrap h out (strict ts)).length + (encode ts).length := by
  simp only [member,Gzip.wrap,List.length_append];omega

theorem zz_cost (d : Option Bytes) (level : Nat) (out : Bytes) (ts : List Token) :
    (stream d level out ts).length + (strict ts).length =
      (Zlib.wrap d level out (strict ts)).length + (encode ts).length := by
  simp only [stream,Zlib.wrap,List.length_append];omega

theorem gz_policy {h : Gzip.Header} {out : Bytes} {k : Nat} (ok : h.Valid)
    (body : Expands limits [] ts out) (cap : out.length ≤ k) (rest : Bytes) :
    Gzip.readMember k (member h out ts++rest) = none ↔
      (member h out ts).length < (Gzip.wrap h out (strict ts)).length := by
  rw [gz_strict ok body cap]
  have gate := mode_cost (fixed_ready body)
  have cost := gz_cost h out ts
  split
  next yes =>
    have := gate.2.mp yes
    exact iff_of_true rfl (by omega)
  next no =>
    have := mt gate.2.mpr no
    exact iff_of_false (by simp) (by omega)

theorem zz_policy {d : Option Bytes} {out : Bytes} {k : Nat} (level : Nat)
    (body : Expands limits (d.getD []) ts out) (cap : out.length ≤ k) (rest : Bytes) :
    Zlib.read d k (stream d level out ts++rest) = none ↔
      (stream d level out ts).length < (Zlib.wrap d level out (strict ts)).length := by
  rw [zz_strict level body cap]
  have gate := mode_cost (fixed_ready body)
  have cost := zz_cost d level out ts
  split
  next yes =>
    have := gate.2.mp yes
    exact iff_of_true rfl (by omega)
  next no =>
    have := mt gate.2.mpr no
    exact iff_of_false (by simp) (by omega)

end RCompress.Deflate.Variant.Dual
