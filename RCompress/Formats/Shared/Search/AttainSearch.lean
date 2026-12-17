import RCompress.Formats.Shared.Search.AllLengths

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

namespace Saturated

def bank : Recipes := ⟨[],List.replicate 255 ⟨0,0,22⟩,List.range 255⟩
def file : Shared.File := ⟨[],[],[bank],[⟨0,0⟩],none⟩
def dict (s : Standard) : Dictionary := ⟨s.dict.words,bank.expand⟩
def shape : Class := ⟨[],.moving true,[]⟩

theorem rowBound {j : Job} {js : List Job} (mem : j ∈ js) : j.rows.length ≤ rowCount js := by
  induction js with
  | nil => contradiction
  | cons a xs ih =>
    unfold rowCount at *
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|rest
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih rest) (Nat.le_add_left ..)

theorem valid : file.Valid false := by
  refine ⟨by decide,⟨by decide,by simp [file]⟩,⟨by decide,?_⟩,?_⟩
  case refine_2 =>
    simp [file,Bindings.Valid,Bindings.present,Bindings.legal,Binding.Valid]
  intro r h
  have e : r = bank := List.mem_singleton.mp h
  subst r
  refine ⟨?_,?_,?_,?_,?_⟩
  · change Affixes.Valid []
    simp [Affixes.Valid,Affixes.wire,Wire.ByteGrammar.boundedList]
  · simp [-List.reduceReplicate,bank]
  · rw [Recipes.required,ite_eq_left (by rfl)]
    simp only [bank,List.length_replicate,List.length_range]
  · intro p m
    simp only [bank,List.mem_range] at m
    omega
  · rintro ⟨r,i⟩ mem
    have h : r ∈ bank.ops := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
    simp [-List.reduceReplicate,bank] at h
    subst r
    change Recipe.legal ⟨0,0,22⟩ 1 _
    simp [Recipe.legal]

theorem compiled (s : Standard) : (file.compile s).order 0 = some [dict s] := rfl

theorem forms (s : Standard) (i : Nat) (t : Transform)
    (found : (dict s).transforms[i]? = some t) : (classify t).1 = shape := by
  have low := (Array.getElem?_eq_some_iff.mp found).choose
  change i < bank.expand.size at low
  rw [Recipes.expand_size] at low
  simp only [bank,List.length_replicate] at low
  have entry : bank.ops[i]? = some ⟨0,0,22⟩ := by
    simp [-List.reduceReplicate,bank,low]
  change bank.expand[i]? = _ at found
  rw [Recipes.expand_at _ entry] at found
  cases found
  have small : i < 65536 := by omega
  simp [-List.reduceReplicate,classify,bank,Recipes.instantiate,Recipes.parameter,Recipes.entries,
    sharedAction,Family.split,shape,low,small]

theorem charge (s : Standard) (out : Bytes) (size : out.length = 4)
    (j : Job) (inList : j ∈ jobs (dict s).transforms) :
    price fewer (dict s) out 4 j = j.rows.length := by
  have w : (band (dict s) 4).size = 1024 := by
    change population depths 4 = _
    decide +kernel
  have bound : j.rows.length ≤ 255 := by
    have T : rowCount (jobs (dict s).transforms) = 255 := by
      rw [count]
      change bank.expand.size = _
      rw [Recipes.expand_size];simp [-List.reduceReplicate,bank]
    exact Nat.le_trans (rowBound inList) (Nat.le_of_eq T)
  by_cases empty : j.rows = []
  · have := unitPrice (dict s) out 4 j
    rw [empty,List.length_nil] at this ⊢;omega
  obtain ⟨⟨p,i⟩,mem⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨t,hit,e⟩ := (partition ..).mp ⟨j,inList,rfl,mem⟩
  have eq := forms s i t hit
  rw [e] at eq
  change j.shape = shape at eq
  simp only [price,pageCharge,onePrice,eq,w,size]
  have p : (peel shape.lead shape.trail out).isSome := by
    rw [show peel shape.lead shape.trail out = some out by simp [peel_iff,shape]]
    rfl
  simp [p,show route shape 4 = .exact 4 by rfl,Nat.min_eq_right (by omega : j.rows.length ≤ 1024)]

theorem full (s : Standard) (out : Bytes) (size : out.length = 4) :
    costAt (buildAt fewer (dict s) 4) out = 255 := by
  rw [card,List.map_congr_left (f := price fewer (dict s) out 4)
    (g := fun j => j.rows.length) (fun j mem => charge s out size j mem)]
  change rowCount (jobs (dict s).transforms) = 255
  rw [count]
  change bank.expand.size = _
  rw [Recipes.expand_size];simp only [bank,List.length_replicate]

theorem tight (s : Standard) (out : Bytes) (size : out.length = 4) :
    total fewer (dict s) out bases = 255 := by
  have upper := across (dict s) out (show bases.Nodup from List.nodup_range' ..)
  have ts : (dict s).transforms.size = 255 := by
    change bank.expand.size = _
    rw [Recipes.expand_size];simp only [bank,List.length_replicate]
  rw [ts] at upper
  apply Nat.le_antisymm upper
  change 255 ≤ (List.map (fun n => costAt (buildAt fewer (dict s) n) out)
    (4::List.range' 5 27)).sum
  rw [List.map_cons,List.sum_cons,full s out size]
  exact Nat.le_add_right ..

end Saturated

end Length

end RCompress.Shared.Search
