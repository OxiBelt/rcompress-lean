import RCompress.Prefix.PackageMerge

namespace RCompress.PrefixCode.PM

variable {xs ys : Prices} {k x : Nat}

theorem cheapest (sub : ys.Sublist xs) (ok : Sorted xs) :
    fee xs ys.length ≤ ys.sum := by
  induction sub with
  | slnil => simp
  | @cons l r a sub ih =>
    obtain ⟨low,sorted⟩ := List.pairwise_cons.mp ok
    have le := ih sorted
    cases l with
    | nil => simp
    | cons b bs =>
      have len := sub.length_le
      rw [List.length_cons] at len le ⊢
      exact Nat.le_trans (front low len) le
  | cons_cons a _ ih =>
    rw [List.length_cons,fee_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih (List.pairwise_cons.mp ok).2) _

def pairs : Prices → Prices
  | [] | [_] => []
  | x :: y :: zs => (x+y) :: pairs zs

theorem pair_count (xs : Prices) : (pairs xs).length = xs.length / 2 := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 x y zs ih =>
    rw [pairs,List.length_cons,ih,List.length_cons,List.length_cons]
    omega

theorem pair_sum (xs : Prices) (k : Nat) (fit : 2*k ≤ xs.length) :
    fee (pairs xs) k = fee xs (2*k) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    obtain _ | ⟨x,xs⟩ := xs
    · simp at fit
    obtain _ | ⟨y,ys⟩ := xs
    · simp at fit;omega
    simp only [List.length_cons] at fit
    rw [pairs,fee_cons,ih ys (by omega),show 2*(k+1) = 2*k+1+1 by omega,fee_cons,fee_cons,
      Nat.add_assoc]

theorem pair_floor (low : ∀ y ∈ xs, x ≤ y) : ∀ p ∈ pairs xs, 2*x ≤ p := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 y z zs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp low
    obtain ⟨c,d⟩ := List.forall_mem_cons.mp b
    rw [pairs,List.forall_mem_cons]
    exact ⟨by omega,ih d⟩

theorem pair_order (ok : Sorted xs) : Sorted (pairs xs) := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [Sorted,pairs]
  | case3 x y zs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok
    obtain ⟨lower,order⟩ := List.pairwise_cons.mp rest
    have le := first _ List.mem_cons_self
    rw [pairs]
    exact List.pairwise_cons.mpr ⟨fun z h => Nat.le_trans (by omega) (pair_floor lower z h),ih order⟩

def promote (base front : Prices) := merge (pairs front) base

theorem promoted {base front : Prices} (a : Sorted base) (b : Sorted front) :
    Sorted (promote base front).values := sorted (pair_order b) a

theorem promote_length (base front : Prices) :
    (promote base front).values.length = front.length/2 + base.length := by
  rw [promote,(fields ..).1,pair_count]

theorem forward {base front : Prices} (a : Sorted base) (b : Sorted front)
    {i j : Nat} (first : i ≤ front.length) (second : j ≤ base.length) :
    let fresh := promote base front
    i/2 + j ≤ fresh.values.length ∧
      fee fresh.values (i/2+j) ≤ fee front i + fee base j := by
  have fit : i/2 ≤ (pairs front).length := by rw [pair_count];omega
  have partialCost := merge_optimal (pair_order b) a fit second rfl
  rw [pair_sum _ _ (by omega)] at partialCost
  refine ⟨by rw [promote_length];omega,Nat.le_trans partialCost ?_⟩
  exact Nat.add_le_add_right (fee_mono _ (by omega)) _

theorem backward (base front : Prices) {k : Nat} (fit : k ≤ (promote base front).values.length) :
    let fresh := promote base front
    let i := fresh.left k
    i ≤ k ∧ 2*i ≤ front.length ∧ k-i ≤ base.length ∧
    fee fresh.values k = fee front (2*i) + fee base (k-i) := by
  have size := fit
  rw [promote,(fields ..).1] at size
  obtain ⟨bound,left,right,eq⟩ := prefix_sum _ _ _ size
  rw [pair_count] at left
  rw [pair_sum _ _ (by omega)] at eq
  exact ⟨bound,by unfold promote;omega,right,eq⟩

end RCompress.PrefixCode.PM
