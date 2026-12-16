import RCompress.Formats.Brotli.Reference.FinalOperation

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def bind (flag : Bool) : Binding := ⟨0,if flag then 1 else 0⟩

def tables (flag : Bool) : Shared.Tables :=
  ⟨[words],if flag then [ops false,ops true] else [ops false],
    ⟨List.replicate 63 (bind false) ++ [bind flag],none⟩⟩

def dict (flag : Bool) : Dictionary := ⟨words.expand,(ops flag).expand⟩

theorem tableValid (flag : Bool) : (tables flag).Valid := by
  refine ⟨⟨by change 1 ≤ 64;decide,?_⟩,⟨?_,?_⟩,?_⟩
  · intro w member
    have eq : w = words := List.mem_singleton.mp member
    exact eq.symm ▸ validWords
  · cases flag <;> decide +kernel
  · intro r hit
    change r ∈ (if flag then [ops false,ops true] else [ops false]) at hit
    split at hit
    · rcases List.mem_cons.mp hit with rfl|t
      · exact recipeValid _
      · cases List.mem_singleton.mp t;exact recipeValid _
    · cases List.mem_singleton.mp hit;exact recipeValid _
  · cases flag <;> simp only [tables,Bindings.Valid,List.length_cons,List.length_nil,↓reduceIte,
      Bool.false_eq_true,Bindings.present,Bindings.legal] <;> decide +kernel

theorem order (flag : Bool) (s : Standard) :
    (tables flag).dictionaries s = List.replicate 63 (dict false) ++ [dict flag] := by
  rw [Shared.Tables.dictionaries]
  simp only [tables,List.map_append,List.map_replicate,List.map_cons,List.map_nil]
  cases flag <;> rfl

theorem slots (flag : Bool) : (dict flag).capacity 4 = fullCapacity := by
  change population words.expand.depths 4 * (ops flag).expand.size = _
  rw [populationSize,Recipes.expand_size,recipeCount]

end Example

end Boundary

end RCompress.Brotli.Singleton
