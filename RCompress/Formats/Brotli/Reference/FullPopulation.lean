import RCompress.Formats.Brotli.Reference.AddressThreshold

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

theorem standardBound (s : Standard) {n : Nat} (hi : n ≤ 31) :
    population s.dict.words.depths n ≤ 2048 := by
  have all : ∀ i : Fin 32, population depths i.val ≤ 2048 := by decide +kernel
  exact all ⟨n,by omega⟩

def Selected (t : Shared.Tables) (d : Dictionary) :=
  ∃ w ∈ t.words, ∃ r ∈ t.recipes, 131100 ≤ w.put.length ∧
    769 ≤ r.put.length ∧ d = ⟨w.expand,r.expand⟩

theorem sourced {t : Shared.Tables} {s : Standard} {n : Nat} {d : Dictionary}
    (valid : t.Valid) (lo : 4 ≤ n) (hi : n ≤ 31)
    (occurs : d ∈ t.dictionaries s) (full : Full n d) : Selected t d := by
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp occurs
  have bound := (Bindings.resolved valid.2.2).2.2.1 _ mem
  let ws := (t.words.map Words.expand).toArray
  let ts := (t.recipes.map Recipes.expand).toArray
  have x : population (ws[b.word.toNat]?.getD s.dict.words).depths n = 32768 := full.1
  have y : (ts[b.ops.toNat]?.getD s.transforms).size = 255 := full.2
  rcases Shared.dispatch Words.expand s.dict.words bound.1 with ⟨_,builtin⟩|⟨w,atW,eqW⟩
  · change ws[b.word.toNat]?.getD s.dict.words = _ at builtin
    rw [builtin] at x
    have := standardBound s hi
    omega
  change ws[b.word.toNat]?.getD s.dict.words = w.expand at eqW
  rw [eqW] at x
  rcases Shared.dispatch Recipes.expand s.transforms bound.2 with ⟨_,builtin⟩|⟨r,atR,eqR⟩
  · change ts[b.ops.toNat]?.getD s.transforms = _ at builtin
    rw [builtin,s.count] at y
    contradiction
  change ts[b.ops.toNat]?.getD s.transforms = r.expand at eqR
  rw [eqR] at y
  have win := List.mem_of_getElem? atW
  refine ⟨w,win,r,List.mem_of_getElem? atR,fullWords (valid.1.2 _ win) lo x,fullRecipes y,?_⟩
  change Shared.resolve ws ts s b = _
  rw [Shared.resolve,eqW,eqR]

end Boundary

end RCompress.Brotli.Singleton
