import RCompress.Algorithms.Checkpoint.BoundaryKey
import RCompress.Formats.Zlib.Preset.UniversalReplacement

namespace RCompress.LZ.Checkpoint
open Credit

open Zlib

/-- A successful token block followed by an independently byte-aligned
    raw DEFLATE input, supplied the prior output as history. -/
def RawSame (rule : Deflate.Dynamic.Rule) (p : Limits) (w b k : Nat) (ts : List Token)
    (h g : Bytes) :=
  ∃ x, Expands p h ts x ∧ Expands p g ts x ∧ ∀ raw : Bytes, raw.length ≤ b →
    Deflate.readStream rule w (h++x) k raw = Deflate.readStream rule w (g++x) k raw

variable {p : Limits} {h g x : Bytes} {ts : List Token}
  {rule : Deflate.Dynamic.Rule} {w b k : Nat}

theorem rawIff (ok : Expands p h ts x) (limit : w ≤ 32768) :
    RawSame rule p w b k ts h g ↔
      observe p (Preset.need w b k) h ts = observe p (Preset.need w b k) g ts := by
  rw [outcome ok,residual,count ok,← cancel h g x,← Preset.executable (rule := rule) limit]
  constructor
  · rintro ⟨y,first,second,same⟩
    obtain rfl := ok.unique first
    exact ⟨second,same⟩
  · rintro ⟨second,same⟩
    exact ⟨x,ok,second,same⟩

theorem rawCut (ok : Expands p h ts x) (limit : w ≤ 32768) (q : Nat) :
    RawSame rule p w b k ts h (retain q h) ↔
    span h.length (Preset.need w b k) ts ≤ q := by
  rw [rawIff ok limit,shortest ok]

theorem rawKey (ok : Expands p h ts x) (limit : w ≤ 32768) (len : g.length = h.length) :
    RawSame rule p w b k ts h g ↔
    key h.length (Preset.need w b k) ts h = key h.length (Preset.need w b k) ts g := by
  have low := (possible.mp ⟨_,ok⟩).2.1
  have room : span h.length (Preset.need w b k) ts ≤ g.length := by unfold span;omega
  rw [rawIff ok limit,classified ok _ room (by rw [len];rfl)]

end RCompress.LZ.Checkpoint
