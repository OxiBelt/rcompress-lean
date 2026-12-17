import RCompress.Formats.Shared.Search.WinningWire
import RCompress.Formats.Brotli.Reference.ConfigurationOracle

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

open Brotli.Singleton

namespace Oracle

def widths (l : Bool) := List.range' 10 (if l then 53 else 15)

theorem windows (n : Nat) (l : Bool) :
    n ∈ widths l ↔ Window.Valid true ⟨n,l⟩ := by
  cases l <;> simp [widths,List.mem_range',Window.Valid] <;> constructor
  all_goals first | (rintro ⟨i,lo,e⟩;omega) | (intro h;exact ⟨n-10,by omega,by omega⟩)

def allChoices (d : Nat) : List Choice :=
  [false,true].flatMap fun l =>
    (Singleton.enumerate l d).flatMap fun x =>
      (widths l).map fun n => ⟨⟨n,l⟩,x.1,x.2⟩

theorem choices {d : Nat} {c : Choice} : c ∈ allChoices d ↔ c.Valid d := by
  rw [allChoices,List.mem_flatMap]
  constructor
  · rintro ⟨l,_,list⟩
    obtain ⟨⟨a,i⟩,hit,more⟩ := List.mem_flatMap.mp list
    obtain ⟨n,lo,rfl⟩ := List.mem_map.mp more
    exact ⟨(windows ..).mp lo,enumerates.mp hit⟩
  · obtain ⟨⟨n,l⟩,a,i⟩ := c
    intro h
    exact ⟨l,by cases l <;> simp,List.mem_flatMap.mpr
      ⟨(a,i),enumerates.mpr h.2,List.mem_map.mpr ⟨n,(windows ..).mpr h.1,rfl⟩⟩⟩

def allIDs (s : Standard) (f : Shared.File) (out : Bytes) :=
  let ds := sources s f
  bases.flatMap fun n =>
    (List.range (Routing.mass n ds)).filterMap fun i =>
      if lookup n ds i = some out then some (OptionID.mk n i) else none

variable {s : Standard} {f : Shared.File} {large : Bool} {n i : Nat} {out wire : Bytes}

theorem ids (ok : f.Valid large) :
    OptionID.mk n i ∈ allIDs s f out ↔ SourceHit s large f n i out := by
  obtain ⟨ord,_,well⟩ := good s ok
  simp only [allIDs,List.mem_flatMap,List.mem_filterMap,List.mem_range,admissible]
  constructor
  · rintro ⟨u,⟨lo,hi⟩,k,_,pick⟩
    split at pick
    next yes => cases pick;exact ⟨ok,lo,hi,_,ord,lookup_iff.mp yes⟩
    next => contradiction
  · rintro ⟨_,lo,hi,ds,h,ref⟩
    rw [ord] at h;cases h
    exact ⟨n,⟨lo,hi⟩,i,(staticBounds ref hi well).1,ite_eq_left (lookup_iff.mpr ref)⟩

def wires (s : Standard) (f : Shared.File) (out : Bytes) : List Bytes :=
  if out = [] then [] else
    (allIDs s f out).flatMap fun a =>
      (allChoices (address f a.id)).map fun c => c.write a.base out.length

theorem language (ok : f.Valid large) :
    wire ∈ wires s f out ↔ Language s large f out wire := by
  unfold wires
  split
  next empty =>
    subst out
    simp [Language,Spelling]
  next live =>
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨n,i⟩,hit,more⟩
      obtain ⟨c,good,rfl⟩ := List.mem_map.mp more
      exact ⟨n,i,(ids ok).mp hit,List.length_pos_iff.mpr live,c,choices.mp good,rfl⟩
    · rintro ⟨n,i,hit,_,c,good,rfl⟩
      exact ⟨⟨n,i⟩,(ids ok).mpr hit,List.mem_map.mpr ⟨c,choices.mpr good,rfl⟩⟩

def best (s : Standard) (f : Shared.File) (out : Bytes) :=
  ((wires s f out).map List.length).min?

theorem matchMinimum (ok : f.Valid large) (s : Standard) (rule : Policy) (out : Bytes) :
    ((prepareIndex rule s f).write out).map List.length = best s f out := by
  cases h : (prepareIndex rule s f).write out with
  | none =>
    have empty : wires s f out = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v mem
      have found := (accepts ok rule s out).mpr ⟨_,(language ok).mp mem⟩
      rw [h] at found
      contradiction
    simp [best,empty]
  | some word =>
    obtain ⟨⟨yes,low⟩,_⟩ := smallest ok h
    symm
    apply List.min?_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨word,(language ok).mpr yes,rfl⟩,?_⟩
    intro k mem
    obtain ⟨v,inList,rfl⟩ := List.mem_map.mp mem
    exact low v ((language ok).mp inList)

end Oracle

end Length

end RCompress.Shared.Search
