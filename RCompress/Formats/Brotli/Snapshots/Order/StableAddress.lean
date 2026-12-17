import RCompress.Formats.Brotli.Snapshots.Order.RankPrefix
import RCompress.Formats.Brotli.Snapshots.Pages.PermutedBook

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette

def getLabel (base : List UInt64) (i : Nat) := base[i]?.getD 0
def arrange (base : List UInt64) (order : List Nat) := order.map (getLabel base)

theorem original (base : List UInt64) : arrange base (List.range base.length) = base := by
  apply List.ext_getElem (by simp [arrange])
  intro i _ hi
  simp [arrange,getLabel,hi]

variable {base vs : List UInt64} {order : List Nat}

theorem shuffled (perm : order.Perm (List.range base.length)) :
    (arrange base order).Perm base :=
  (perm.map (getLabel base)).trans (List.Perm.of_eq (original base))

theorem mapped (ok : Represents base vs) (perm : order.Perm (List.range base.length)) :
    Represents (arrange base order) vs := Page.permuted ok (shuffled perm)

theorem into (ok : Represents base vs) : ranks base vs ⊆ List.range base.length :=
  fun _ h => List.mem_range.mpr (live ok h)

theorem localIndex (ok : Represents base vs) (perm : order.Perm (List.range base.length))
    {x : UInt64} (h : x ∈ vs) :
    (arrange base order).idxOf x = order.idxOf (base.idxOf x) := by
  have old := (ok.2 x).mpr h
  have e := List.idxOf_lt_length_of_mem old
  have mem := perm.mem_iff.mpr (List.mem_range.mpr e)
  have pos := List.idxOf_lt_length_of_mem mem
  have hit : (arrange base order)[order.idxOf (base.idxOf x)]? = some x := by
    rw [arrange,List.getElem?_map,List.getElem?_eq_getElem pos,List.getElem_idxOf,
      Option.map_some,getLabel,Palette.read ok h,Option.getD_some]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact (congrArg (arrange base order).idxOf eq.symm).trans ((mapped ok perm).1.idxOf_getElem _ lt)

theorem rankEq (ok : Represents base vs) (perm : order.Perm (List.range base.length)) :
    ranks (arrange base order) vs = rank order (ranks base vs) := by
  rw [ranks,rank,ranks,List.map_map]
  exact List.map_congr_left fun _ hit => localIndex ok perm hit

theorem exactSet {other : List UInt64} (nd : base.Nodup) (perm : other.Perm base) :
    ∃ order, order.Perm (List.range base.length) ∧ arrange base order = other := by
  have all : ranks base base = List.range base.length := by
    apply List.ext_getElem (by simp [ranks])
    intro i h hi
    simp only [ranks,List.getElem_map,List.getElem_range,nd.idxOf_getElem]
  refine ⟨ranks base other,by rw [←all];exact perm.map base.idxOf,?_⟩
  rw [arrange,ranks,List.map_map]
  conv => rhs; rw [←List.map_id other]
  apply List.map_congr_left
  intro x hit
  have mem := perm.mem_iff.mp hit
  rw [Function.comp_apply,getLabel,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem),
    List.getElem_idxOf,Option.getD_some,id_eq]

end Pages

end RCompress.Brotli.Snapshots.OrderDP
