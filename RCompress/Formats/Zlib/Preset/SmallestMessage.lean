import RCompress.Formats.Zlib.Preset.PresetEnvelope

import RCompress.Cost.MemberSize

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Compare complete zlib files with a fixed two-byte header. The body
    allowance includes DICTID and ADLER32 in addition to b raw bytes. -/
def Compatible (m : Header) (b k : Nat) (d e : Bytes) :=
  ∀ body : Bytes, body.length ≤ b+8 →
    Zlib.decode (some d) k (m.bytes ++ body) = Zlib.decode (some e) k (m.bytes ++ body)

def vacant := Deflate.serializeFixed []

theorem vacantLength : vacant.length = 2 := by
  rw [vacant,Deflate.serialized_size];rfl

theorem vacantRaw (w : Nat) (h : Bytes) : Deflate.Stream .complete w h [] vacant := by
  let bits := Deflate.fixedBlock true []
  refine ⟨bits,List.replicate (padding bits.length) false,.last (.fixed ?_),?_,?_⟩
  · exact ⟨[],Deflate.body_encoding.mpr ⟨Deflate.fixed_ready (.nil []),rfl⟩,.nil _⟩
  · rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
  · rw [vacant,Deflate.serializeFixed,unpack_pack];rfl

variable {m : Header} {b k : Nat} {d e body out : Bytes}

theorem shortest (valid : m.Valid) (on : m.preset)
    (ok : Zlib.decode (some d) k (m.bytes++body) = some out) : 10 ≤ body.length := by
  obtain ⟨_,raw,rfl,grammar⟩ := (decode valid on).mp ok
  rw [size]
  have := Deflate.stream_min grammar
  omega

theorem tooShort (valid : m.Valid) (on : m.preset) (low : b < 2) (k : Nat) (d e : Bytes) :
    Compatible m b k d e := by
  intro body len
  have reject (x : Bytes) : Zlib.decode (some x) k (m.bytes++body) = none := by
    cases h : Zlib.decode (some x) k (m.bytes++body) with
    | none => rfl
    | some out => have hi := shortest valid on h;omega
  rw [reject,reject]

theorem identify (valid : m.Valid) (on : m.preset) (room : 2 ≤ b)
    (same : Compatible m b k d e) : Adler.digest d = Adler.digest e := by
  have len : (envelope d vacant []).length ≤ b+8 := by rw [size,vacantLength];omega
  have ok := (decode (k := k) (d := d) valid on).mpr
    ⟨Nat.zero_le _,vacant,rfl,vacantRaw m.window d⟩
  rw [same _ len] at ok
  obtain ⟨_,_,eq,_⟩ := (decode valid on).mp ok
  exact (injective eq).1

end RCompress.Zlib.Preset
