import RCompress.Formats.Brotli.Reference.WideVectors

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

open ByteGrammar

def wordCost (t : Shared.Tables) := (t.words.flatMap Words.put).length
def recipeCost (t : Shared.Tables) := (t.recipes.flatMap Recipes.put).length
def bindingCost (t : Shared.Tables) :=
  (Bindings.put t.words.length t.recipes.length t.map).length

theorem layout {large : Bool} {f : Shared.File} {raw : Bytes}
    (ok : Shared.File.WireWord large f raw) :
    ∃ field, Varint.Spells f.lz.length field ∧
    raw.length = 4+field.length+f.lz.length+wordCost f.tables+
      recipeCost f.tables+bindingCost f.tables := by
  obtain ⟨_,field,spells,_,rfl⟩ := ok
  refine ⟨_,spells,?_⟩
  simp only [Shared.File.writeWith,Shared.File.signature,Shared.Tables.put,putList,
    wordCost,recipeCost,bindingCost,List.length_append,List.length_cons,List.length_nil]
  omega

theorem repeated {α : Type} (f : α → Bytes) (k : Nat)
    (size : ∀ x, (f x).length = k) (xs : List α) :
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,size,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem mapCharge {t : Shared.Tables} (someTables : 0 < t.words.length+t.recipes.length) :
    bindingCost t = 1+t.map.pairs.length*2+(Bindings.contextBytes t.map.contexts).length := by
  rw [bindingCost,Bindings.put,ite_eq_right (by omega),Bindings.bytes,List.length_append,
    putList,List.length_cons,repeated Binding.put 2 (fun _ => rfl),Nat.add_comm _ 1]

theorem mapFloor {t : Shared.Tables} (ok : t.Valid) (length : t.map.pairs.length = 64) :
    130 ≤ bindingCost t := by
  have pos : 0 < t.words.length+t.recipes.length := by
    by_cases eq : t.words.length+t.recipes.length = 0
    · have h := ok.2.2
      rw [Bindings.Valid,ite_eq_left eq] at h
      rw [h] at length
      contradiction
    · omega
  rw [mapCharge pos,length]
  unfold Bindings.contextBytes
  split <;> simp <;> omega

theorem recipeBytes (r : Recipes) :
    r.put.length = 4+(r.strings.flatMap Affixes.item).length+r.ops.length*3+r.params.length*2 := by
  simp only [Recipes.put,Affixes.put,Affixes.wire,putList,List.length_cons,List.length_nil,
    List.length_append,little_length,repeated Recipe.put 3 (fun _ => rfl),
    repeated (little 2) 2 (fun _ => little_length ..)]
  omega

end Boundary

end RCompress.Brotli.Singleton
