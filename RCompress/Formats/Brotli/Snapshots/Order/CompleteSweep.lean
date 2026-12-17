import RCompress.Formats.Brotli.Snapshots.Order.EmitWinner

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

open Palette

variable (h : Filter) (v : Policy) {us : List Nat} {base vs other : List UInt64} {u : Nat}

theorem wins (ok : Eligible base vs) (hit : u ∈ 0::us) (legal : Represents other vs) :
    (make h v us base vs).bytes ≤ (Page.Ends.table u other vs).bytes := by
  have low := baseBound h v us ok legal
  by_cases zero : u = 0
  · subst u;exact low
  by_cases high : vs.length ≤ 8*u
  · exact Nat.le_trans low (unpaged high)
  have listed := (List.mem_cons.mp hit).resolve_left zero
  have active : live u (ranks base vs).length := ⟨by omega,by
    rw [ranks,List.length_map];omega⟩
  have same := (List.perm_ext_iff_of_nodup legal.1 ok.1.1).mpr
    (fun x => (legal.2 x).trans (ok.1.2 x).symm)
  obtain ⟨o,p,rfl⟩ := exactSet ok.1.1 same
  rw [charged h v us ok,priced ok.1 p]
  exact Nat.add_le_add_right
    (dominatesAll h v (scope ok) {best := plain _ _} listed active p) _

theorem coincide (us : List Nat) (ok : Eligible base vs) :
    (make h v us base vs).bytes = (Tail.choose v us base vs).2.bytes := by
  apply Nat.le_antisymm
  · have mem : Tail.choose v us base vs ∈ options v us base vs := List.minOn_mem
    generalize Tail.choose v us base vs = found at mem ⊢
    rcases List.mem_cons.mp mem with rfl|later
    · exact baseBound h v _ ok ok.1
    obtain ⟨k,hk,selected⟩ := List.mem_filterMap.mp later
    rw [offer] at selected
    split at selected
    next => contradiction
    next =>
      obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp selected
      rw [fixed] at a
      split at a
      next eq => cases a;exact baseBound h v _ ok ok.1
      next =>
        obtain ⟨_,b,rfl⟩ := Option.map_eq_some_iff.mp a
        exact wins h v ok (List.mem_cons_of_mem _ hk)
          (mapped ok.1 (sound (into ok.1) b).2.1)
  · have a := valid h v us ok
    exact Tail.global v ok.1 ok.2.1 ok.2.2 a.2 (mapped ok.1 a.1.1)

theorem allPeriods (ok : Eligible base vs) (u : Nat) (legal : Represents other vs) :
    (make h v (periods vs.length) base vs).bytes ≤ (Page.Ends.table u other vs).bytes := by
  rw [coincide h v _ ok]
  exact every v ok.1 ok.2.1 ok.2.2 u legal

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
