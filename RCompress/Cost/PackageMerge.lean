import RCompress.Prefix.OmitTop

namespace RCompress.PrefixCode.PM

theorem bounded_rows (xs : Prices) (b : Nat) (active : 2 ≤ xs.length) :
    ((trace xs xs (b-2)).map List.length).sum ≤
      (b-2)*((2*xs.length+6)/8) :=
  mask_bound xs xs (by omega) _

theorem deflate_trace {xs : Prices} (active : 2 ≤ xs.length) (size : xs.length ≤ 286) :
    ((trace xs xs (15-2)).map List.length).sum ≤ 936 := by
  have := bounded_rows xs 15 active
  omega

theorem pair_total (xs : Prices) : (pairs xs).sum ≤ xs.sum := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 x y zs ih =>
    rw [pairs,List.sum_cons,List.sum_cons,List.sum_cons]
    omega

theorem merge_total (xs ys : Prices) :
    (merge xs ys).values.sum = xs.sum + ys.sum := by
  rw [merge.eq_def]
  split
  · simp
  · simp
  next x xs y ys =>
    split
    · have tail := merge_total xs (y::ys)
      simp only [Merge.push,List.sum_cons] at tail ⊢
      omega
    · have tail := merge_total (x::xs) ys
      simp only [Merge.push,List.sum_cons] at tail ⊢
      omega
termination_by xs.length+ys.length
decreasing_by all_goals subst_vars; simp <;> omega

def row (base : Prices) : Nat → Prices
  | 0 => base
  | i+1 => (promote base (row base i)).values

theorem row_size (base : Prices) (positive : 0 < base.length) (i : Nat) :
    (row base i).length < 2*base.length := by
  induction i with
  | zero => rw [row];omega
  | succ i ih =>
    rw [row,promote_length]
    omega

theorem weight_bound (base : Prices) (i : Nat) : (row base i).sum ≤ (i+1)*base.sum := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    have := pair_total (row base i)
    rw [row,promote,merge_total,Nat.succ_mul]
    omega

theorem adjusted_sum (b : Nat) (xs : Prices) :
    (adjusted b xs).sum = scale xs.length b * xs.sum + xs.length := by
  have total (s : Nat) (vs : Prices) :
      (vs.map (fun v => s*v+1)).sum = s*vs.sum + vs.length := by
    induction vs with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add]
      omega
  exact total ..

/-- Each row's total and hence every individual package weight fits
    in 48 bits under these bounds. -/
theorem deflate_price {i : Nat} {xs : Prices} (size : xs.length ≤ 286)
    (count : xs.sum ≤ 2^32) (level : i < 15) :
    (row (adjusted 15 xs) i).sum < 2^48 := by
  have charge := weight_bound (adjusted 15 xs) i
  rw [adjusted_sum] at charge
  have unit : scale xs.length 15 ≤ 4291 := by unfold scale;omega
  have le := Nat.mul_le_mul unit count
  have := Nat.mul_le_mul (show i+1 ≤ 15 by omega) (Nat.add_le_add le size)
  omega

def scans (i n : Nat) : List Nat → Nat
  | [] => n
  | k :: ks => (k-i) + 1 + scans k (n-(k-i)) ks

theorem scan_work {xs : List Nat} {i n : Nat} (order : Sorted xs)
    (fit : ∀ k ∈ xs, i ≤ k ∧ k ≤ i+n) :
    scans i n xs = n + xs.length := by
  induction xs generalizing i n with
  | nil => simp [scans]
  | cons k ks ih =>
    obtain ⟨range,tail⟩ := List.forall_mem_cons.mp fit
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp order
    have le : ∀ j ∈ ks, k ≤ j ∧ j ≤ k+(n-(k-i)) :=
      fun j mem => ⟨head j mem,by have := tail j mem;omega⟩
    rw [scans,ih rest le,List.length_cons]
    omega

/-- Exact reserved mask bytes, independent of the price distribution.
    The recurrence prices a whole byte even for the partial last octet. -/
def bytes (n m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let up := m/2+n
    (up+7)/8 + bytes n up j

theorem allocation (base front : Prices) (levels : Nat) :
    ((trace base front levels).map List.length).sum = bytes base.length front.length levels := by
  induction levels generalizing front with
  | zero => rfl
  | succ j ih =>
    have size : (promote base front).mask.length = (promote base front).values.length := by
      rw [promote,(fields ..).1,(fields ..).2.1]
    rw [trace,List.map_cons,List.sum_cons,ih,Wire.pack_length,size,promote_length,bytes]

theorem allocation_mono {n m p q : Nat} (a : n ≤ p) (b : m ≤ q) (k : Nat) :
    bytes n m k ≤ bytes p q k := by
  induction k generalizing m q with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [bytes,bytes]
    exact Nat.add_le_add (by omega) (ih (by omega))

theorem deflate_exact (base : Prices) (size : base.length ≤ 286) :
    ((trace base base (15-2)).map List.length).sum ≤ 900 := by
  rw [allocation]
  exact Nat.le_trans (allocation_mono size size _) (by decide : bytes 286 286 13 ≤ 900)

theorem capacities :
    bytes 286 286 14 = 972 ∧ bytes 286 286 13 = 900 ∧
    bytes 30 30 13 = 100 ∧ bytes 19 19 5 = 24 := by decide +kernel

end RCompress.PrefixCode.PM
