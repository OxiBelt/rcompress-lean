import RCompress.Formats.Zlib.Preset.CataloguePackets

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

variable {ds es : List Bytes} {db db' : Index} {m : Header} {k : Nat} {src out : Bytes}

theorem none_iff (ok : ValidIndex ds db) :
    decode db k src = .absent ↔ ∀ y, ¬Allowed ds k src y := by
  have spec := exactFile ok k src
  exact ⟨fun h => by rw [h] at spec;exact spec,fun h => Answer.unique spec h⟩

theorem unique_iff (ok : ValidIndex ds db) :
    decode db k src = .single out ↔
      Allowed ds k src out ∧ ∀ y, Allowed ds k src y → y = out := by
  have spec := exactFile ok k src
  constructor
  · intro h
    rw [h] at spec
    exact ⟨(spec out).mpr rfl,fun _ => (spec _).mp⟩
  · rintro ⟨hit,only⟩
    exact Answer.unique spec (show Answer.Exact _ (.single out) from
      fun y => ⟨only y,fun h => h.symm ▸ hit⟩)

theorem ambiguous_iff (ok : ValidIndex ds db) :
    decode db k src = .ambiguous ↔
      ∃ x y, Allowed ds k src x ∧ Allowed ds k src y ∧ x ≠ y := by
  have spec := exactFile ok k src
  exact ⟨fun h => by rw [h] at spec;exact spec,fun h => Answer.unique spec h⟩

theorem increase (sub : ds ⊆ es) {j : Nat} (more : k ≤ j) (yes : Allowed ds k src out) :
    Allowed es j src out := by
  refine ⟨Nat.le_trans yes.1 more,?_⟩
  rcases yes.2 with bare|⟨d,h,p⟩
  · exact .inl bare
  · exact .inr ⟨d,sub h,p⟩

theorem persists (a : ValidIndex ds db) (b : ValidIndex es db') (sub : ds ⊆ es)
    {j : Nat} (more : k ≤ j) (h : decode db k src = .ambiguous) :
    decode db' j src = .ambiguous := by
  obtain ⟨x,y,u,v,ne⟩ := (ambiguous_iff a).mp h
  exact (ambiguous_iff b).mpr ⟨x,y,increase sub more u,increase sub more v,ne⟩

end Catalogue

end RCompress.Zlib.Preset
