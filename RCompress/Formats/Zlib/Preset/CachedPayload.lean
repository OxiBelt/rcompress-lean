import RCompress.Formats.Zlib.Preset.AcceptedFile

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

/-- The four-byte output checksum is the entire required suffix. -/
def run (w k : Nat) (d body : Bytes) : Option Bytes := do
  let (out,rest) ← Deflate.readStream .complete w d k body
  if rest = big 4 (Adler.checksum out) then some out else none

def cached (w k : Nat) (body : Bytes) (a : Image) := run w k (a.history w) body

variable {w k : Nat} {d body out : Bytes} {m : Header}

theorem payload : run w k d body = some out ↔ Payload w k d body out := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Adler.checksum_eq]
  constructor
  · rintro ⟨x,t,hit,done⟩
    split at done
    next eq =>
      cases done
      subst t
      obtain ⟨le,r,valid,cut⟩ := Deflate.stream_iff.mp hit
      exact ⟨le,r,cut,valid⟩
    next => contradiction
  · rintro ⟨room,r,rfl,raw⟩
    exact ⟨out,big 4 (Adler.digest out),Deflate.stream_iff.mpr ⟨room,r,raw,rfl⟩,by simp⟩

theorem faithful (small : w ≤ 32768) :
    cached w k body (freeze d) = some out ↔ Payload w k d body out := by
  have eq : retain w ((freeze d).history w) = retain w d := by
    rw [history small,Credit.shrink (Nat.le_refl _)]
  rw [cached,run,Preset.observe eq .complete]
  exact payload

theorem original (ok : m.Valid) (on : m.preset) (d body : Bytes) (k : Nat) :
    cached m.window k body (freeze d) =
      Zlib.decode (some d) k (word m (Adler.digest d) body) := by
  apply Option.ext
  intro y
  rw [faithful (window ok),seed ok on (Adler.digest_bound d),and_iff_right rfl]

end Catalogue

end RCompress.Zlib.Preset
