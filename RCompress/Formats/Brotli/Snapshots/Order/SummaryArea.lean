import RCompress.Formats.Brotli.Snapshots.Order.DivisorEvents

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Independent rectangle oracle. Rows and columns are numbered from one. -/
def grid (m k : Nat) :=
  ((List.range k).map fun i =>
    (List.range m).countP (fun j => decide ((j+1)*(i+1) ≤ m))).sum

theorem initialCount (n t : Nat) :
    (List.range n).countP (fun j => decide (j+1 ≤ t)) = min n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih,List.countP_cons,List.countP_nil]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem area (m k : Nat) : grid m k = pairs m k := by
  unfold grid pairs
  apply congrArg (List.sum (α := Nat))
  apply List.map_congr_left
  intro i _
  have direct := initialCount m (m/(i+1))
  rw [Nat.min_eq_right (Nat.div_le_self ..)] at direct
  rw [←direct]
  apply List.countP_congr
  intro j _
  simp only [decide_eq_true_eq]
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos i)).symm

theorem wider (m : Nat) {k j : Nat} (le : k ≤ j) : pairs m k ≤ pairs m j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k;exact Nat.le_refl _
  | succ j ih =>
    by_cases same : k = j+1
    · subst k;exact Nat.le_refl _
    · rw [nextPair]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem sumCap (x : List Nat) (f : Nat → Nat) (cap : Nat)
    (h : ∀ i ∈ x, f i ≤ cap) : (x.map f).sum ≤ x.length*cap := by
  have le := Page.Ends.sumBound (x.map f) cap (List.forall_mem_map.mpr h)
  rwa [List.length_map,Nat.mul_comm cap] at le

theorem block (m q : Nat) (pos : 0 < q) :
    pairs m (q-1+q) ≤ pairs m (q-1)+m := by
  rw [pairs,List.range_add,List.map_append,List.sum_append,List.map_map,pairs]
  apply Nat.add_le_add_left
  refine Nat.le_trans (sumCap _ _ (m/q) ?_) ?_
  · intro i _
    simp only [Function.comp_apply]
    exact Nat.div_le_div_left (by omega) pos
  · rw [List.length_range]
    exact Nat.mul_div_le ..

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
