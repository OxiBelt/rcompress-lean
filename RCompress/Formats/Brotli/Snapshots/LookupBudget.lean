import RCompress.Formats.Brotli.Snapshots.EarlyStop

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Online

/-- Count one equality check per examined existing label. On the
    first occurrence only the labels preceding the new one exist. -/
def Balanced (s : Buffer) :=
  s.comparisons+s.table.size = s.stream.toList.sum+s.stream.size

theorem keeps {s out : Buffer} {k : Nat} {x : UInt64}
    (inv : Balanced s) (h : add k s x = some out) : Balanced out := by
  have le : s.table.idxOf x ≤ s.table.size := by
    rw [ordinal,←Array.length_toList]
    exact List.idxOf_le_length
  dsimp only [add] at h
  split at h
  · cases h
    simp only [Balanced,Array.toList_push,Array.size_push,List.sum_append,List.sum_singleton] at inv ⊢
    omega
  · split at h
    · cases h
      simp only [Balanced,Array.toList_push,Array.size_push,List.sum_append,List.sum_singleton] at inv ⊢
      omega
    · contradiction

theorem preserve {s out : Buffer} {k : Nat} {xs : List UInt64}
    (inv : Balanced s) (h : feed k s xs = some out) : Balanced out := by
  induction xs generalizing s with
  | nil => cases h;exact inv
  | cons x xs ih =>
    change ((add k s x).bind fun next => feed k next xs) = some out at h
    obtain ⟨mid,e,done⟩ := Option.bind_eq_some_iff.mp h
    exact ih (keeps inv e) done

theorem exactWork {k : Nat} {xs : List UInt64} {out : Buffer} (h : build k xs = some out) :
    out.comparisons + (support xs).length = (ranks out.table.toList xs).sum + xs.length ∧
    out.comparisons ≤ xs.length*k := by
  have a := preserve (s := {}) (by rfl) (show feed k {} xs = some out from h)
  obtain ⟨table,_,stream,work⟩ := invariant h
  rw [Balanced,stream,(output h).1] at a
  rw [←sizeEq table,Array.length_toList]
  exact ⟨a,work⟩

theorem stopCost {k : Nat} {vs : List UInt64} (bad : build k vs = none) :
    ∃ pre x post s, vs = pre ++ x :: post ∧ build k pre = some s ∧ add k s x = none ∧
      s.table.size = k ∧ s.comparisons + k ≤ (pre.length+1)*k ∧ (pre.length+1)*k ≤ vs.length*k := by
  obtain ⟨pre,x,post,eq,_,s,h,stop⟩ := abort (empty k) bad
  obtain ⟨_,small,_,work⟩ := invariant h
  have full : s.table.size = k := by
    dsimp only [add] at stop
    split at stop
    · contradiction
    · split at stop
      · contradiction
      · omega
  refine ⟨pre,x,post,s,eq,h,stop,full,?_,?_⟩
  · rw [Nat.succ_mul];omega
  · apply Nat.mul_le_mul_right
    rw [eq,List.length_append,List.length_cons]
    omega

end Online

end Palette

end RCompress.Brotli.Snapshots
