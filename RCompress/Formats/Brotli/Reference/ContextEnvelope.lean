import RCompress.Formats.Brotli.Reference.TableExtent

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Context

/-- Specialize a single static source order. Repeated bindings remain distinct. -/
def ahead {α : Type} (xs : List α) (i : Nat) :=
  if h : i < xs.length then xs[i] :: xs.eraseIdx i else xs

theorem ahead_perm {α : Type} (xs : List α) (i : Nat) :
    (ahead xs i).Perm xs := by
  unfold ahead
  split
  · exact remove_front _ _ _
  · exact List.Perm.refl _

theorem erase_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.eraseIdx i).map f = (xs.map f).eraseIdx i := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

def select (b : Bindings) (ctx : Nat) : List Binding :=
  match b.contexts with
  | none => b.pairs
  | some xs => ahead b.pairs (xs[ctx]?.getD 0).toNat

def trim (file : Shared.File) (ctx : Nat) : Shared.File :=
  ⟨file.lz,file.tables.words,file.tables.recipes,select file.tables.map ctx,none⟩

variable {file : Shared.File} {large : Bool} {ctx : Nat}

theorem permutation (b : Bindings) (ctx : Nat) :
    (select b ctx).Perm b.pairs := by
  unfold select
  split
  · exact List.Perm.refl _
  · exact ahead_perm ..

theorem legal (ok : file.Valid large) (ctx : Nat) : (trim file ctx).Valid large := by
  refine ⟨ok.1,ok.2.1,ok.2.2.1,?_⟩
  have v := ok.2.2.2
  change Bindings.Valid file.tables.words.length file.tables.recipes.length
    ⟨select file.tables.map ctx,none⟩
  unfold Bindings.Valid at v ⊢
  split at v
  next h => rw [ite_eq_left h,v];rfl
  next h =>
    rw [ite_eq_right h]
    have p := permutation file.tables.map ctx
    change Bindings.present _ _ _ at v
    exact ⟨p.length_eq.symm ▸ v.1,p.length_eq.symm ▸ v.2.1,
      fun a m => v.2.2.1 a (p.mem_iff.mp m),trivial⟩

theorem agree (s : Standard) (ok : file.Valid large) (lt : ctx < 64) (q : Nat) :
    ((trim file ctx).compile s).order q = (file.compile s).order ctx := by
  have v := (Bindings.resolved ok.2.2.2).2.2.2
  simp only [trim,Shared.File.compile,Sources.order,Shared.Tables.dictionaries,select]
  cases h : file.tables.map.contexts with
  | none => rfl
  | some xs =>
    rw [h] at v
    obtain ⟨len,all⟩ := v
    have pos : ctx < xs.length := by omega
    have i := all _ (List.getElem_mem pos)
    simp [List.getElem?_eq_getElem pos,ahead,i,erase_map]

end Context

end Boundary

end RCompress.Brotli.Singleton
