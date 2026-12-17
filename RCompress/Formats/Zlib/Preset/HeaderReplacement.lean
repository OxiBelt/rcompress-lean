import RCompress.Formats.Zlib.Preset.SmallestMessage

namespace RCompress.Zlib.Preset
open Wire LZ

variable {m : Header} {b k : Nat} {d e body out : Bytes}

theorem replace (valid : m.Valid) (on : m.preset) (id : Adler.digest d = Adler.digest e)
    (inside : Within .complete m.window b k d e) (len : body.length ≤ b+8)
    (ok : Zlib.decode (some d) k (m.bytes++body) = some out) :
    Zlib.decode (some e) k (m.bytes++body) = some out := by
  obtain ⟨room,x,rfl,raw⟩ := (decode valid on).mp ok
  rw [size] at len
  exact (decode valid on).mpr
    ⟨room,x,by rw [envelope,envelope,id],(inside x out (by omega) room).mp raw⟩

theorem acceptable (valid : m.Valid) (on : m.preset) (id : Adler.digest d = Adler.digest e)
    (same : retain (need m.window b k) d = retain (need m.window b k) e) :
    Compatible m b k d e := by
  intro body len
  apply Option.ext
  intro y
  exact ⟨replace valid on id (sufficientCaps same _) len,
    replace valid on id.symm (sufficientCaps same.symm _) len⟩

theorem bare (valid : m.Valid) (off : m.preset = false)
    (d e : Option Bytes) (body : Bytes) (k : Nat) :
    Zlib.read d k (m.bytes++body) = Zlib.read e k (m.bytes++body) := by
  simp [Zlib.read,Header.read_bytes valid,readSeed,off]

end RCompress.Zlib.Preset
