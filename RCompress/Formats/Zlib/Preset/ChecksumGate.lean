import RCompress.Formats.Zlib.Preset.ExactTask

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def digestOnly (w k : Nat) (ts : List Token) (h : Bytes) : Option Nat :=
  (Demand.forward (Fused.policy w) (Adler.emitter false) (Demand.sumMode true) Adler.start h k ts).map
    Demand.Summary.adler

variable {t : Task} {ts : List Token} {w k c : Nat} {h body : Bytes}

theorem value (w k : Nat) (ts : List Token) (h : Bytes) :
    digestOnly w k ts h = (Live.expand Tape.splitEngine w h k ts).map Adler.digest := by
  have eq := Inspect.expand (Adler.verified false) (Demand.sumValid true) w h k ts
  change Demand.forward _ _ _ Adler.start _ _ _ = _ at eq
  rw [digestOnly,eq,Option.map_map]
  apply congrArg (fun f => Option.map f _)
  funext x
  exact Demand.adler_eq h x

theorem checks :
    digestOnly w k ts h = some c ↔
      ∃ y, Expands (Fused.policy w) h ts y ∧ y.length ≤ k ∧ Adler.digest y = c := by
  rw [value,Option.map_eq_some_iff]
  simp only [Live.expand_iff,and_assoc]

def passes (t : Task) (w k : Nat) (h : Bytes) :=
  (digestOnly w k t.tokens h).any (fun n => t.trailer == big 4 n)

theorem accepted :
    passes t w k h ↔ ∃ y, t.Admits w k h y := by
  simp only [passes,Option.any_eq_true,checks,beq_iff_eq,Task.Admits]
  constructor
  · rintro ⟨_,⟨_,r,le,rfl⟩,eq⟩;exact ⟨_,r,le,eq⟩
  · rintro ⟨x,r,le,eq⟩;exact ⟨_,⟨x,r,le,rfl⟩,eq⟩

theorem matchesWire (ok : Represents t body) :
    passes t w k h ↔ (Catalogue.run w k h body).isSome := by
  rw [accepted,Option.isSome_iff_exists]
  simp only [direct ok]

end Project

end Catalogue

end RCompress.Zlib.Preset
