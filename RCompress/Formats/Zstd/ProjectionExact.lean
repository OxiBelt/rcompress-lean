import RCompress.Formats.Zstd.ProjectionSeries

namespace RCompress.Zstd.Compact
open Seq.Count

variable {fs : List Frame} {xs ys out : Bytes} {p : Rule} {cfg : Policy} {k : Nat}

theorem syntax_iff :
    (project p xs).isSome = true ↔ xs ≠ [] ∧ ∃ fs, Series fs xs := by
  constructor
  · intro present
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp present
    exact sound hit
  · rintro ⟨ne,_,wire⟩
    obtain ⟨_,found,_⟩ := ready wire ne p
    exact Option.isSome_iff_exists.mpr ⟨_,found⟩

theorem unique {gs : List Frame} (one : Series fs xs) (two : Series gs xs) : fs = gs :=
  Option.some.inj ((series_iff.mpr one).symm.trans (series_iff.mpr two))

theorem compatible (got : project p xs = some ys) :
    Stream cfg ys out ↔ Accepts p cfg xs out := by
  constructor
  · rintro ⟨_,_,series,sem⟩
    obtain ⟨ne,fs,original⟩ := sound got
    obtain ⟨_,done,_,wire,_⟩ := ready original ne p
    rw [got] at done
    cases done
    rw [unique series wire] at sem
    exact ⟨ne,_,original,joined.mp sem⟩
  · rintro ⟨ne,fs,original,sem⟩
    obtain ⟨_,done,yes,wire,_⟩ := ready original ne p
    rw [got] at done
    cases done
    exact ⟨yes,_,wire,joined.mpr sem⟩

def decodeWith (p : Rule) (cfg : Policy) (k : Nat) (xs : Bytes) :=
  (project p xs).bind (decode cfg k)

theorem decode_with :
    decodeWith p cfg k xs = some out ↔ Accepts p cfg xs out ∧ out.length ≤ k := by
  rw [decodeWith,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,hit,result⟩
    rw [decode_iff,compatible hit] at result
    exact result
  · rintro ⟨sem,le⟩
    obtain ⟨_,wire,_⟩ := sem.2
    obtain ⟨_,done,_⟩ := ready wire sem.1 p
    exact ⟨_,done,(decode_iff cfg ..).mpr ⟨(compatible done).mpr sem,le⟩⟩

theorem preserve (cfg : Policy) (k : Nat) (xs : Bytes) :
    decodeWith .firstByte cfg k xs = decode cfg k xs := by
  apply Option.ext
  intro out
  rw [decode_with,standard,decode_iff]

end RCompress.Zstd.Compact
