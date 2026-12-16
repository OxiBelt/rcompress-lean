import RCompress.Formats.Zstd.Huffman.Reduction.IncrementalCost

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def admits (d : Description) := Eligible d (target 0)
instance (d : Description) : Decidable (admits d) := inferInstanceAs (Decidable (Eligible d (target 0)))

theorem input (a : Pairs.Origin) :
    Binary (Pairs.weights a) ∧ 1 ∈ Pairs.weights a ∧
      (0 ∈ Pairs.weights a ↔ a.val ≠ 0) := by
  refine ⟨?_,by simp [Pairs.weights],by simp [Pairs.weights]⟩
  intro x h
  simp only [Pairs.weights,List.mem_append,List.mem_replicate] at h
  omega

theorem reuse (a : Pairs.Origin) (d : Description) :
    Eligible d (Pairs.weights a) ↔ admits d ∧ (a.val = 0 ∨ 0 < massAt d.weights 0) := by
  have ⟨shape,one,zero⟩ := input a
  have bound := a.isLt
  have len := Pairs.explicit_count a
  constructor
  · rintro ⟨v,_,_,live⟩
    refine ⟨⟨v,by decide,by decide,?_⟩,?_⟩
    · intro x hit
      have e : x = 1 := by simpa [target] using hit
      subst x
      exact live _ one
    · by_cases empty : a.val = 0
      · exact .inl empty
      · exact .inr (live _ (zero.mpr empty))
  · rintro ⟨⟨valid,_,_,seen⟩,z⟩
    refine ⟨valid,by omega,by omega,?_⟩
    intro x hit
    have small := shape x hit
    by_cases e : x = 0
    · subst x
      exact z.resolve_left (zero.mp hit)
    · have eq : x = 1 := by omega
      rw [eq]
      exact seen 1 (by decide)

theorem plain (a : Pairs.Origin) : FitsDirect (Pairs.weights a) ↔ a.val ≤ 113 := by
  have live := (input a).1
  have len := Pairs.explicit_count a
  exact ⟨fun h => by have := h.2.1;omega,
    fun h => ⟨by omega,by omega,fun x e => by have := live x e;omega⟩⟩

end RCompress.Zstd.Huffman.Reduction
