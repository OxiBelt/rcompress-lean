import RCompress.Formats.Zlib.Preset.ParsedTask

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def Task.Admits (t : Task) (w k : Nat) (h y : Bytes) :=
  Expands (Fused.policy w) h t.tokens y ∧ y.length ≤ k ∧ t.trailer = big 4 (Adler.digest y)

variable {t : Task} {w k : Nat} {h y body : Bytes}

theorem decomposed (ok : Represents t body) :
    Payload w k h body y ↔ t.Admits w k h y := by
  obtain ⟨len,r,rfl,spelling⟩ := ok
  constructor
  · rintro ⟨le,raw,eq,wire⟩
    have count := congrArg List.length eq
    simp only [List.length_append,big_length,len] at count
    obtain ⟨rfl,tag⟩ := List.append_inj eq (by omega)
    exact ⟨spelling.output.mp wire,le,tag⟩
  · rintro ⟨runs,le,tag⟩
    exact ⟨le,r,by rw [tag],spelling.output.mpr runs⟩

theorem exposed (ok : Payload w k h body y) (width : Nat) :
    ∃ a, parse width body = some a ∧ a.Admits w k h y := by
  obtain ⟨le,r,rfl,wire⟩ := ok
  obtain ⟨ts,spelling,run⟩ := Context.split.mp wire
  exact ⟨⟨ts,big 4 (Adler.digest y)⟩,exact.mpr
    ⟨big_length ..,r,rfl,spelling⟩,run,le,rfl⟩

theorem direct (ok : Represents t body) :
    Catalogue.run w k h body = some y ↔ t.Admits w k h y :=
  payload.trans (decomposed ok)

theorem absent {width : Nat} (bad : parse width body = none) (w k : Nat) (h : Bytes) :
    Catalogue.run w k h body = none := by
  cases hit : Catalogue.run w k h body with
  | none => rfl
  | some y =>
    obtain ⟨_,p,_⟩ := exposed (payload.mp hit) width
    rw [bad] at p;contradiction

end Project

end Catalogue

end RCompress.Zlib.Preset
