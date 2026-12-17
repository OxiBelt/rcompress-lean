import RCompress.Formats.Zstd.Catalogue.Allocation.ReceiverManifest

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

variable {es : List Entry} {c : Contract} {f : Route} {pool : List Nat}
  {fs : List Frame} {a b : Store c} {i : Nat} {d : Dictionary}

theorem requestOK (left : provision c es = .ok a)
    (right : provision c (shifted f es) = .ok b)
    (legal : Legal fs (es.map Entry.slot) pool f) (small : FiniteIds pool)
    (used : i ∈ requests fs) (supplied : chooseDictionary a.settings i = some d) :
    f i < 2^32 ∧ Equivalent a.settings b.settings i (f i) := by
  rcases (selectIff (provisionIff.mp left)).mp supplied with
    ⟨e,mem,rfl,_⟩|⟨rfl,free,rfl⟩
  · have limit := destination mem legal.1.1 small
    have listed : assign (f e.slot) e.src ∈ shifted f es := List.mem_map_of_mem mem
    exact ⟨limit,aliasCompatible left right rfl mem listed limit⟩
  · have kept : f 0 = 0 := legal.1.2 _ free
    have absent : 0 ∉ (shifted f es).map Entry.slot := by
      rw [slots]
      exact legal.2 ⟨used,free⟩
    have empty : chooseDictionary b.settings 0 = some emptyDictionary :=
      (selectIff (provisionIff.mp right)).mpr (Or.inr ⟨rfl,absent,rfl⟩)
    rw [kept]
    exact ⟨by decide,rfl,_,_,supplied,empty,rfl,rfl⟩

theorem mentioned {h : Header} {bs : List Block} {cs : Option Nat}
    (mem : Frame.standard h bs cs ∈ fs) : h.dictionary ∈ requests fs := by
  induction fs with
  | nil => contradiction
  | cons fr fs ih =>
    rcases List.mem_cons.mp mem with eq|next
    · subst fr;simp [requests]
    · cases fr <;> simp [requests,ih next]

theorem outputOf {ys : Bytes} {p : Policy} {fr : Frame}
    (ok : Joined (FrameOutput p) fs ys) (mem : fr ∈ fs) :
    ∃ x, FrameOutput p fr x := by
  induction ok with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,head⟩
    · exact ih later

theorem eligibleAll {ys : Bytes} (left : provision c es = .ok a)
    (right : provision c (shifted f es) = .ok b)
    (legal : Legal fs (es.map Entry.slot) pool f) (small : FiniteIds pool)
    (delivered : Joined (FrameOutput a.settings) fs ys) :
    ∀ fr ∈ fs, eligible a.settings b.settings f fr := by
  intro fr mem
  obtain ⟨out,valid⟩ := outputOf delivered mem
  cases valid with
  | skip => rfl
  | standard win chosen =>
    obtain ⟨limit,effect⟩ := requestOK left right legal small (mentioned mem) chosen
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,compatibleIff]
    exact ⟨⟨⟨limit,win⟩,win⟩,effect⟩

end RCompress.Zstd.Catalogue.Allocation
