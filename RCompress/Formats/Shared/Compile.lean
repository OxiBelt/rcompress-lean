import RCompress.Formats.Shared.Dictionary
import RCompress.Formats.Brotli.Store

namespace RCompress.Shared
open Brotli

def wellFormed (d : Dictionary) :=
  d.words.Valid ∧ (∀ w ∈ d.words.depths, w ≤ 15) ∧ d.transforms.size ≤ 255 ∧
  ∀ t ∈ d.transforms, t.lead.length + t.trail.length ≤ 510

theorem capacity_bound {d : Dictionary} (ok : wellFormed d) (n : Nat) :
    d.capacity n ≤ 8355840 := by
  have width : (d.words.depths[n]?).getD 0 ≤ 15 := by
    cases got : d.words.depths[n]? with
    | none => decide
    | some v => exact ok.2.1 _ (List.mem_of_getElem? got)
  have cap : population d.words.depths n ≤ 32768 := by
    simp only [population]
    split
    · decide
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) width
  exact Nat.mul_le_mul cap ok.2.2.1

theorem word_bound {d : Dictionary} {n id : Nat} {out : Bytes}
    (ok : wellFormed d) (hit : d.get n id = some out) (high : n ≤ 31) : out.length ≤ 541 :=
  Nat.le_trans (Dictionary.result_bound ok.1 hit ok.2.2.2) (by omega)

def resolve (ws : Array WordList) (ts : Array (Array Transform)) (s : Standard)
    (b : Binding) : Dictionary :=
  ⟨ws[b.word.toNat]?.getD s.dict.words,ts[b.ops.toNat]?.getD s.transforms⟩

def Tables.dictionaries (f : Tables) (s : Standard) :=
  let words := (f.words.map Words.expand).toArray
  let ops := (f.recipes.map Recipes.expand).toArray
  f.map.pairs.map (resolve words ops s)

theorem dispatch {α β : Type} {xs : List α} {i : Nat} (project : α → β)
    (fallback : β) (ok : i ≤ xs.length) :
    let value := ((xs.map project).toArray[i]?).getD fallback
    (i = xs.length ∧ value = fallback) ∨
      (∃ x, xs[i]? = some x ∧ value = project x) := by
  by_cases last : i = xs.length
  · exact .inl ⟨last,by simp [last]⟩
  · have lt : i < xs.length := by omega
    exact .inr ⟨_,List.getElem?_eq_getElem lt,by simp [lt]⟩

theorem Tables.well {f : Tables} {s : Standard} {d : Dictionary} (ok : f.Valid)
    (mem : d ∈ f.dictionaries s) : wellFormed d := by
  obtain ⟨b,bind,rfl⟩ := List.mem_map.mp mem
  have bounds := (Bindings.resolved ok.2.2).2.2.1 _ bind
  let words := ((f.words.map Words.expand).toArray[b.word.toNat]?).getD s.dict.words
  let ops := ((f.recipes.map Recipes.expand).toArray[b.ops.toNat]?).getD s.transforms
  have wordOK : words.Valid ∧ (∀ w ∈ words.depths, w ≤ 15) := by
    rcases dispatch Words.expand s.dict.words bounds.1 with ⟨_,deflt⟩ | ⟨w,found,eq⟩
    · change words = _ at deflt
      rw [deflt]
      exact ⟨s.valid,by simp [Standard.dict,depths]⟩
    · change words = _ at eq
      rw [eq]
      have valid := ok.1.2 _ (List.mem_of_getElem? found)
      refine ⟨Words.valid valid,?_⟩
      intro v h
      change v ∈ [0,0,0,0] ++ w.widths.map UInt8.toNat at h
      rcases List.mem_append.mp h with start | later
      · simp at start;omega
      · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp later
        exact valid.2.1 _ mem
  have opsOK : ops.size ≤ 255 ∧ ∀ t ∈ ops, t.lead.length + t.trail.length ≤ 510 := by
    rcases dispatch Recipes.expand s.transforms bounds.2 with ⟨_,deflt⟩ | ⟨g,found,eq⟩
    · change ops = _ at deflt
      rw [deflt,s.count]
      refine ⟨by decide,?_⟩
      intro t mem
      have bound : t.lead.length + t.trail.length ≤ 13 :=
        of_decide_eq_true (List.all_eq_true.mp s.short _ (by simpa using mem))
      omega
    · change ops = _ at eq
      rw [eq,Recipes.expand_size]
      have valid := ok.2.1.2 _ (List.mem_of_getElem? found)
      exact ⟨Nat.le_of_lt_succ valid.2.1,fun _ m => Recipes.affix_limit valid m⟩
  exact ⟨wordOK.1,wordOK.2,opsOK⟩

def File.compile (d : File) (s : Standard) : Sources :=
  ⟨d.lz.toArray,d.tables.dictionaries s,
    d.tables.map.contexts.map (fun xs => (xs.map UInt8.toNat).toArray)⟩

theorem remove_front {α : Type} (xs : List α) (i : Nat) (lt : i < xs.length) :
    List.Perm (xs[i] :: xs.eraseIdx i) xs := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a as ih =>
    cases i with
    | zero => exact List.Perm.refl _
    | succ k =>
      have small : k < as.length := Nat.succ_lt_succ_iff.mp lt
      have tail := ih k small
      exact (List.Perm.swap a as[k] _).trans (List.Perm.cons a tail)

theorem File.order {d : File} {large : Bool} (s : Standard) (ok : d.Valid large)
    {id : Nat} (lt : id < 64) :
    ∃ ds, (d.compile s).order id = some ds ∧ ds.Perm (d.tables.dictionaries s) := by
  have valid := (Bindings.resolved ok.2.2.2).2.2.2
  simp only [compile,Sources.order]
  cases h : d.tables.map.contexts with
  | none => exact ⟨_,rfl,List.Perm.refl _⟩
  | some xs =>
    rw [h] at valid
    obtain ⟨len,all⟩ := valid
    have ctx : id < xs.length := by omega
    have found : xs[id].toNat < (d.tables.dictionaries s).length := by
      simp only [Tables.dictionaries,List.length_map]
      exact all _ (List.getElem_mem ctx)
    refine ⟨_,?_,remove_front _ _ found⟩
    simp [List.getElem?_eq_getElem ctx,List.getElem?_eq_getElem found]

theorem File.compiled_valid {d : File} {large : Bool} {s : Standard} (ok : d.Valid large)
    {id : Nat} (lt : id < 64) :
    ∃ ds, (d.compile s).order id = some ds ∧ 1 ≤ ds.length ∧ ds.length ≤ 64 ∧
      ∀ dict ∈ ds, wellFormed dict := by
  obtain ⟨ds,h,perm⟩ := d.order s ok lt
  have size := Bindings.resolved ok.2.2.2
  have len : ds.length = d.tables.map.pairs.length := by
    rw [perm.length_eq,Tables.dictionaries,List.length_map]
  exact ⟨ds,h,len.symm ▸ size.1,len.symm ▸ size.2.1,fun _ mem =>
    Tables.well ok.2 (perm.mem_iff.mp mem)⟩

end RCompress.Shared
