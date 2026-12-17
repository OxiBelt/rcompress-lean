import RCompress.Formats.Zlib.Preset.KeyTransfer

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def trial (t : Task) (w k : Nat) (xs : List Image) :=
  resolve (restore t w k) (Project.summarize t w k xs)

def reconstructions : Answer → Nat
  | .single _ => 1
  | _ => 0

theorem sound (t : Task) (w k : Nat) (xs : List Image) :
    (trial t w k xs).Exact (Outputs t w k xs) :=
  mapped (exactKeys ..) (realized ..)

theorem exactTrial {t : Task} {body : Bytes} (form : Represents t body) (m : Header)
    (k : Nat) (xs : List Image) :
    trial t m.window k xs = Catalogue.evaluate m k body xs :=
  Answer.unique (Answer.congruent (sound ..) (fun _ => image form)) (solution ..)

theorem once (t : Task) (w k : Nat) (xs : List Image) :
    reconstructions (Project.summarize t w k xs) ≤ 1 ∧
      reconstructions (trial t w k xs) = reconstructions (Project.summarize t w k xs) := by
  have ok := exactKeys t w k xs
  rw [trial]
  cases h : Project.summarize t w k xs with
  | absent => exact ⟨Nat.zero_le _,rfl⟩
  | ambiguous => exact ⟨Nat.zero_le _,rfl⟩
  | single z =>
    rw [h] at ok
    obtain ⟨y,_,yes⟩ := result ((ok z).mpr rfl)
    rw [resolve,yes]
    exact ⟨Nat.le_refl _,rfl⟩

theorem exactlyOne (t : Task) (w k : Nat) (xs : List Image) :
    reconstructions (Project.summarize t w k xs) = 1 ↔
      ∃ y, trial t w k xs = .single y := by
  rw [←(once t w k xs).2]
  cases trial t w k xs <;> simp [reconstructions]

end Project

end Catalogue

end RCompress.Zlib.Preset
