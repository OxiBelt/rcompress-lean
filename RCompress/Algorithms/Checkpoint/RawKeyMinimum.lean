import RCompress.Algorithms.Checkpoint.RawContinuation
import RCompress.Algorithms.Checkpoint.CheckpointMinimum
import RCompress.Formats.Zlib.Preset.FirstDifference

namespace RCompress.LZ.Checkpoint
open Credit

open Zlib

variable {p : Limits} {h g x y : Bytes} {ts : List Token}
  {w b k : Nat} {rule : Deflate.Dynamic.Rule}

theorem witness (rule : Deflate.Dynamic.Rule) (ok : Expands p h ts x)
    (other : Expands p g ts y) (len : g.length = h.length) (limit : w ≤ 32768)
    (ne : key h.length (Preset.need w b k) ts h ≠ key h.length (Preset.need w b k) ts g) :
    let i := Preset.shared w (h++x) (g++y)
    x ≠ y ∨ (i < Preset.need w b k ∧ (Preset.probe i).length ≤ b ∧
      Preset.Witness rule w k (h++x) (g++y) (Preset.probe i) ∧
      ∀ raw : Bytes, raw.length < (Preset.probe i).length →
        Deflate.readStream rule w (h++x) k raw = Deflate.readStream rule w (g++y) k raw) := by
  dsimp only
  by_cases eq : x = y
  · right
    subst y
    have diff : retain (Preset.need w b k) (h++x) ≠ retain (Preset.need w b k) (g++x) := by
      intro equal
      exact ne ((rawKey (rule := rule) ok limit len).mp
        ⟨x,ok,other,(Preset.executable limit).mpr equal⟩)
    let i := Preset.shared w (h++x) (g++x)
    have need := Preset.windowSubset w b k
    have hit : i < Preset.need w b k := Nat.lt_of_not_ge (fun e =>
      diff ((Preset.through need _ _).mp e))
    have changed := (Preset.divergence w (h++x) (g++x)).2.2 (by change i < w;omega)
    obtain ⟨price,proof⟩ := Preset.separates rule limit hit changed
    refine ⟨hit,price,proof,?_⟩
    intro raw shorter
    have le : Preset.need w raw.length k ≤ i := by
      by_cases after : i < Preset.need w raw.length k
      · exact False.elim (Nat.not_le_of_gt shorter (Preset.range after).2.2.2)
      · omega
    have same := (Preset.through (Preset.windowSubset w raw.length k) _ _).mp le
    exact (Preset.executable (rule := rule) limit).mpr same raw (Nat.le_refl _)
  · exact Or.inl eq

theorem rawMinimum (ok : Expands p h ts x) (limit : w ≤ 32768) (save : Bytes → Nat)
    (capacity : Nat) (fits : ∀ a : Bytes, a.length = h.length → save a < capacity)
    (faithful : ∀ a g : Bytes, a.length = h.length → g.length = h.length →
      save a = save g → RawSame rule p w b k ts a g) :
    2^bits h.length (Preset.need w b k) ts ≤ capacity := by
  refine minimum ok _ save capacity fits ?_
  intro a g la lg same
  obtain ⟨v,valid⟩ := anySource ok la
  exact (rawIff valid limit).mp (faithful _ _ la lg same)

theorem rawAchieved (ok : Expands p h ts x) (limit : w ≤ 32768) :
    let r := Preset.need w b k
    let label := code h.length r ts h
    label < 2^bits h.length r ts ∧
      RawSame rule p w b k ts h (expandCode h.length r ts label) := by
  intro r label
  have eq := (achieved ok r h rfl).2
  exact ⟨codeSpace ..,(rawIff ok limit).mpr eq.symm⟩

end RCompress.LZ.Checkpoint
