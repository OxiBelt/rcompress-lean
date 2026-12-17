import RCompress.Algorithms.Checkpoint.LivePositions
import RCompress.Algorithms.Credit.SpanStop

namespace RCompress.LZ.Checkpoint
open Credit

open Std

def remote (w : Nat) (ts : List Token) (k : Nat) :=
  (plan w ts k {}).toList.map (· + k)

theorem ascending (s : TreeSet Nat) : s.toList.Pairwise (· < ·) :=
  TreeSet.ordered_toList.imp fun cmp => Nat.compare_eq_lt.mp cmp

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem shiftEq (ok : Expands p h ts x) (k : Nat) :
    remote p.window ts k = (indices ts).filter (k ≤ ·) := by
  have l : (remote p.window ts k).Pairwise (· < ·) :=
    (ascending _).map _ (fun _ _ cmp => Nat.add_lt_add_right cmp k)
  have r : ((indices ts).filter (k ≤ ·)).Pairwise (· < ·) := by
    rw [← planned ok]
    exact (ascending _).filter _
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ lo hi => by omega) l r ?_
  apply (List.perm_ext_iff_of_nodup (l.imp (fun lt => Nat.ne_of_lt lt))
    (r.imp (fun lt => Nat.ne_of_lt lt))).mpr
  intro j
  simp only [remote,stopped ok,List.mem_map,TreeSet.mem_toList,mark_iff,
    List.mem_filter,membership,decide_eq_true_eq]
  constructor
  · rintro ⟨i,mem,rfl⟩
    exact ⟨mem.resolve_left (by simp),by omega⟩
  · rintro ⟨hit,ge⟩
    exact ⟨j-k,Or.inr (by rwa [Nat.sub_add_cancel ge]),Nat.sub_add_cancel ge⟩

theorem shifted (ok : Expands p h ts x) (n r : Nat) :
    let k := live n r ts
    List.range k ++ remote p.window ts k = addresses n r ts := by
  dsimp only
  rw [addresses,unionList,shiftEq ok]

end RCompress.LZ.Checkpoint
