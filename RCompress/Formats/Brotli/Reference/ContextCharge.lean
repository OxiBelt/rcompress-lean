import RCompress.Formats.Brotli.Reference.ContextEnvelope

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Context

def surcharge (b : Bindings) := if b.contexts.isSome then 64 else 0

variable {file : Shared.File} {large : Bool}

theorem skip (absent : file.tables.map.contexts = none) (ctx : Nat) :
    trim file ctx = file := by
  simp [trim,select,absent]
  rw [← absent]

theorem bill (ok : file.Valid large) (ctx : Nat) :
    bindingCost file.tables =
      bindingCost (trim file ctx).tables + surcharge file.tables.map := by
  cases h : file.tables.map.contexts with
  | none => simp [skip h,surcharge,h]
  | some xs =>
    have v := ok.2.2.2
    have pos : 0 < file.tables.words.length + file.tables.recipes.length := by
      by_cases z : file.tables.words.length + file.tables.recipes.length = 0
      · rw [Bindings.Valid,ite_eq_left z] at v
        rw [v] at h;contradiction
      · omega
    have size := (Bindings.resolved v).2.2.2
    rw [h] at size
    have count : xs.length = 64 := size.1
    have pos' : 0 < (trim file ctx).tables.words.length +
        (trim file ctx).tables.recipes.length := pos
    rw [mapCharge pos,mapCharge pos']
    simp [trim,Bindings.contextBytes,surcharge,h,count,(permutation file.tables.map ctx).length_eq]

theorem billField (ok : file.Valid large) (ctx : Nat) (field : Bytes) :
    (file.writeWith field).length =
      ((trim file ctx).writeWith field).length + surcharge file.tables.map := by
  have eq := bill ok ctx
  unfold bindingCost at eq
  simp only [Shared.File.writeWith,Shared.Tables.put,List.length_append,trim] at eq ⊢
  omega

theorem billPut (ok : file.Valid large) (ctx : Nat) :
    file.put.length = (trim file ctx).put.length + surcharge file.tables.map :=
  billField ok ctx _

theorem remove {rawBytes : Bytes} (word : Shared.File.WireWord large file rawBytes) (ctx : Nat) :
    ∃ short, Shared.File.WireWord large (trim file ctx) short ∧
      rawBytes.length = short.length + surcharge file.tables.map := by
  obtain ⟨ok,field,spell,len,rfl⟩ := word
  exact ⟨_,⟨legal ok ctx,field,spell,len,rfl⟩,billField ok ctx field⟩

end Context

end Boundary

end RCompress.Brotli.Singleton
