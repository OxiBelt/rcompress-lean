import RCompress.Formats.Deflate.Coupled.NibbleWrap

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

variable {a : Window} {xs : Bytes}

theorem canonicalBytes {xs : Bytes} (ok : Within a xs) : Spells a xs (payloadBytes a xs) := by
  match xs with
  | [] => rw [payloadBytes];exact .stop (by decide)
  | [x] => rw [payloadBytes];exact .last (ok x List.mem_cons_self)
  | x::y::zs =>
    obtain ⟨one,ps⟩ := List.forall_mem_cons.mp ok
    obtain ⟨two,more⟩ := List.forall_mem_cons.mp ps
    rw [payloadBytes]
    exact .next one two (canonicalBytes (xs := zs) more)

def frame (h : Zlib.Header) (d : Option Bytes) (xs raw : Bytes) :=
  h.bytes ++ Zlib.dictID d ++ raw ++ big 4 (Adler.checksum xs)

theorem seeded (ok : Within a xs) (mode : Probe.Mode) {h : Zlib.Header} {d : Option Bytes}
    (valid : h.Valid) (dict : h.preset = d.isSome) {k : Nat} (bound : xs.length ≤ k) :
    zlib mode d k (frame h d xs (store a xs).toList) = some xs := by
  rw [zlib_eq,materialized,frame,Adler.checksum_eq]
  apply Zlib.decode_iff.mpr
  refine ⟨bound,.data (history := d.getD []) valid ?_
    ((canonicalBytes ok).stream h.window (d.getD [])) (beField_iff.mpr ⟨Adler.digest_bound _,rfl⟩)⟩
  rw [dict]
  cases d with
  | none => exact .bare
  | some bytes =>
    rw [Zlib.dictID,Adler.checksum_eq]
    exact .dict rfl (beField_iff.mpr ⟨Adler.digest_bound bytes,rfl⟩)

theorem member_ok (ok : Within a xs) (mode : Probe.Mode) {h : Gzip.Header}
    (valid : h.Valid) {k : Nat} (bound : xs.length ≤ k) :
    gzip mode k (Gzip.wrap h xs (store a xs).toList) = some xs := by
  rw [gzip_eq,materialized]
  exact Gzip.decode_iff.mpr ⟨bound,(Gzip.wrap_spec valid (legal ok)).file⟩

end RCompress.Deflate.Coupled.Nibble
