import RCompress.Formats.Zlib.Preset.HistorySeparation

namespace RCompress.Zlib.Preset
open Wire LZ

def Equivalent (rule : Deflate.Dynamic.Rule) (w b k : Nat) (h g : Bytes) :=
  ∀ raw : Bytes, raw.length ≤ b →
    Deflate.readStream rule w h k raw = Deflate.readStream rule w g k raw

variable {w b k : Nat} {h g : Bytes} {rule : Deflate.Dynamic.Rule}

theorem language (limit : w ≤ 32768) :
    Within rule w b k h g ↔ retain (need w b k) h = retain (need w b k) g := by
  refine ⟨fun ok => (visible ..).mpr ?_,fun same => sufficientCaps same _⟩
  intro i hit
  apply Decidable.byContradiction
  intro ne
  obtain ⟨len,_,room,win⟩ := separates rule limit hit ne
  have eq := ok _ _ len room
  rcases win with ⟨yes,no⟩|⟨yes,no⟩
  · exact no (eq.mp yes)
  · exact no (eq.mpr yes)

theorem executable (limit : w ≤ 32768) :
    Equivalent rule w b k h g ↔ retain (need w b k) h = retain (need w b k) g := by
  refine ⟨fun ok => (language (rule := rule) limit).mp ?_,fun same _ len => preserveRead _ len same⟩
  intro raw out len room
  have eq (d : Bytes) : Deflate.readStream rule w d k raw = some (out,[]) ↔
      Deflate.Stream rule w d out raw := by simp [Deflate.stream_iff,room]
  rw [←eq,←eq,ok raw len]

theorem universal (limit : w ≤ 32768) : Same rule w h g ↔ retain w h = retain w g := by
  refine ⟨fun ok => ?_,fun eq => sufficient eq rule⟩
  have cap : Within rule w 5 3 h g := fun raw out _ _ => ok raw out
  have eq := (language limit).mp cap
  rwa [show need w 5 3 = w from Nat.min_eq_left limit] at eq

theorem tinyBasis (limit : w ≤ 32768) :
    Same rule w h g ↔ Equivalent rule w 5 3 h g := by
  rw [universal limit,executable limit,show need w 5 3 = w from Nat.min_eq_left limit]

theorem windowSubset (w b k : Nat) : need w b k ≤ w := by
  rw [need]
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left ..

end RCompress.Zlib.Preset
