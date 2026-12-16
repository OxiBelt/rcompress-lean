import RCompress.Formats.Brotli.Reference.CompactData

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def rule (cut : Bool) : Recipe := ⟨0,0,if cut then 1 else 0⟩
def ops (cut : Bool) : Recipes := ⟨[],List.replicate 254 (rule false) ++ [rule cut],[]⟩
def effect (cut : Bool) : Transform := ⟨[],if cut then .omitLast 1 else .identity,[]⟩

theorem recipeCount (cut : Bool) : (ops cut).ops.length = 255 := by
  unfold ops
  simp only [List.length_append,List.length_replicate,List.length_singleton]

theorem noParams (cut : Bool) : (ops cut).ops.any Recipe.shifts = false := by
  rw [List.any_eq_false]
  intro r mem
  simp only [ops,List.mem_append,List.mem_replicate,List.mem_singleton] at mem
  rcases mem with ⟨_,rfl⟩|rfl
  · decide
  · cases cut <;> decide

theorem recipeValid (cut : Bool) : (ops cut).Valid := by
  refine ⟨?_,by rw [recipeCount];decide,?_,?_,?_⟩
  · change Affixes.Valid []
    simp [Affixes.Valid,Affixes.wire,ByteGrammar.boundedList]
  · rw [Recipes.required,noParams]
    rfl
  · intro p h;contradiction
  · rintro ⟨r,i⟩ hit
    have h : r ∈ (ops cut).ops := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
    simp only [ops,List.mem_append,List.mem_replicate,List.mem_singleton] at h
    change r.legal 1 0
    rcases h with ⟨_,rfl⟩|rfl
    · decide
    · cases cut <;> decide

theorem recipeLength (cut : Bool) : (ops cut).put.length = 769 := by
  rw [recipeBytes,recipeCount]
  rfl

theorem entry (cut : Bool) {i : Nat} (hi : i < 255) :
    (ops cut).expand[i]? = some (effect (cut && i == 254)) := by
  by_cases last : i = 254
  · subst i
    have h : (ops cut).ops[254]? = some (rule cut) := by
      change (List.replicate 254 _ ++ [_])[254]? = _
      rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
        List.length_replicate];rfl
    rw [Recipes.expand_at _ h]
    cases cut <;> rfl
  · have h : (ops cut).ops[i]? = some (rule false) := by
      change (List.replicate 254 _ ++ [_])[i]? = _
      rw [List.getElem?_append_left (by rw [List.length_replicate];omega),
        List.getElem?_replicate,ite_eq_left (by omega)]
    rw [Recipes.expand_at _ h,show (i == 254) = false by simp [last],Bool.and_false]
    rfl

end Example

end Boundary

end RCompress.Brotli.Singleton
