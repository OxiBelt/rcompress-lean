import RCompress.Formats.Brotli.Snapshots.LocalLabels

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Online

theorem ordinal (a : Array UInt64) (x : UInt64) : Array.idxOf x a = a.toList.idxOf x := by
  have h := List.idxOf_toArray (as := a.toList) (a := x)
  rwa [Array.toArray_toList] at h

theorem unchanged {x : UInt64} {book : List UInt64} (h : x ∈ book) (ys : List UInt64) :
    (book++ys).idxOf x = book.idxOf x := by
  induction book with
  | nil => contradiction
  | cons a as ih =>
    rw [List.cons_append,List.idxOf_cons,List.idxOf_cons]
    split
    · rfl
    next no =>
      have ne : x ≠ a := fun eq => no (beq_iff_eq.mpr eq.symm)
      rw [ih ((List.mem_cons.mp h).resolve_left ne)]

theorem missing {x : UInt64} {book : List UInt64} (h : x ∉ book) :
    book.idxOf x = book.length :=
  Nat.le_antisymm List.idxOf_le_length
    (Nat.le_of_not_gt (fun lt => h (List.idxOf_lt_length_iff.mp lt)))

theorem fresh {x : UInt64} {book : List UInt64} (h : x ∉ book) :
    (book++[x]).idxOf x = book.length := by
  induction book with
  | nil => simp
  | cons a as ih =>
    have ne : ¬(a == x) = true := by
      intro eq
      exact h ((beq_iff_eq.mp eq) ▸ List.mem_cons_self)
    rw [List.cons_append,List.idxOf_cons,ite_eq_right ne,List.length_cons,
      ih (fun mem => h (List.mem_cons_of_mem _ mem))]

theorem fixed {vs book : List UInt64} (ok : Represents book vs) (ys : List UInt64) :
    ranks (book++ys) vs = ranks book vs := by
  exact List.map_congr_left fun x mem => unchanged ((ok.2 x).mpr mem) ys

theorem extended {vs book : List UInt64} (ok : Represents book vs)
    {x : UInt64} (h : x ∉ book) : Represents (book++[x]) (vs++[x]) := by
  refine ⟨List.nodup_append.mpr ⟨ok.1,by simp,?_⟩,?_⟩
  · intro a mem b hb eq
    have eq' : a = x := eq.trans (List.mem_singleton.mp hb)
    exact h (eq' ▸ mem)
  · intro y
    simp [ok.2 y]
end Online

end Palette

end RCompress.Brotli.Snapshots
