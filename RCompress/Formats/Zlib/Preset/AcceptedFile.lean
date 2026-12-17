import RCompress.Formats.Zlib.Preset.ReadOpening

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

def word (m : Header) (i : Nat) (body : Bytes) := m.bytes ++ (big 4 i ++ body)

def Payload (w k : Nat) (d body out : Bytes) :=
  out.length ≤ k ∧ ∃ raw, body = raw ++ big 4 (Adler.digest out) ∧
    Deflate.Stream .complete w d out raw

variable {m : Header} {i k : Nat} {d body out : Bytes} {ds : List Bytes}

theorem seed (valid : m.Valid) (on : m.preset) (fits : i < 2^32) :
    Zlib.decode (some d) k (word m i body) = some out ↔
      Adler.digest d = i ∧ Payload m.window k d body out := by
  rw [word,Preset.decode valid on]
  constructor
  · rintro ⟨le,r,eq,raw⟩
    rw [envelope,List.append_assoc] at eq
    have idEqual := congrArg (readBig 4) eq
    rw [readBig_emit fits,readBig_emit (Adler.digest_bound d)] at idEqual
    obtain ⟨id,rest⟩ := Prod.mk.inj (Option.some.inj idEqual)
    exact ⟨id.symm,le,r,rest,raw⟩
  · rintro ⟨rfl,le,r,rfl,raw⟩
    exact ⟨le,r,by rw [envelope,List.append_assoc],raw⟩

theorem mandatory (valid : m.Valid) (on : m.preset) :
    Zlib.decode none k (word m i body) ≠ some out := by
  intro yes
  obtain ⟨_,_,bad,_⟩ := presetExists valid on yes
  contradiction

theorem selection (valid : m.Valid) (on : m.preset) (fits : i < 2^32) :
    Allowed ds k (word m i body) out ↔
    ∃ d ∈ ds, Adler.digest d = i ∧ Payload m.window k d body out := by
  rw [possible,or_iff_right (mandatory valid on)]
  simp only [seed valid on fits]

theorem rawRoom (ok : Payload m.window k d body out) :
    6 ≤ body.length ∧ ∃ raw, body = raw ++ big 4 (Adler.digest out) ∧
      raw.length = body.length-4 := by
  obtain ⟨_,r,rfl,s⟩ := ok
  have le := Deflate.stream_min s
  simp only [List.length_append,big_length]
  exact ⟨by omega,r,rfl,by omega⟩

end Catalogue

end RCompress.Zlib.Preset
