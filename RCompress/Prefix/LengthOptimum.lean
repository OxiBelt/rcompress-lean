import RCompress.Prefix.Lengths

namespace RCompress.PrefixCode.PM

def patternOf (b k : Nat) := List.replicate (b-k) 0 ++ List.replicate k 1

def raise (xs ys : List Nat) := List.zipWith (· + ·) xs ys

/-- A width k spends one coin at each of the k largest denominations. -/
def columns (b : Nat) : List Nat → List Nat
  | [] => List.replicate b 0
  | k :: ks => raise (patternOf b k) (columns b ks)

variable {b k : Nat} {xs ys ls : List Nat}

theorem mass_append (a c : List Nat) : mass (a++c) = mass a + 2^a.length * mass c := by
  induction a with
  | nil => simp [mass]
  | cons x a ih =>
    rw [List.cons_append,mass,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_comm _ 2,Nat.mul_assoc,mass]
    omega

theorem mass_raise (same : xs.length = ys.length) :
    mass (raise xs ys) = mass xs + mass ys := by
  induction xs generalizing ys with
  | nil => simp [show ys = [] from List.length_eq_zero_iff.mp same.symm];rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      change mass ((x+y)::raise xs ys) = _
      rw [mass,mass,mass,ih (Nat.succ.inj same)]
      omega

theorem pattern_mass (le : k ≤ b) :
    mass (patternOf b k) + 2^(b-k) = 2^b := by
  have zeros : mass (List.replicate (b-k) 0) = 0 := by simpa using full_mass 0 (b-k)
  have ones : mass (List.replicate k 1) + 1 = 2^k := by simpa using full_mass 1 k
  rw [patternOf,mass_append,zeros,List.length_replicate,Nat.zero_add,
    ← Nat.mul_succ,Nat.succ_eq_add_one,ones,← Nat.pow_add,Nat.sub_add_cancel le]

theorem pattern_size (le : k ≤ b) : (patternOf b k).length = b := by
  simp [patternOf,Nat.sub_add_cancel le]

theorem pattern_weight (b k : Nat) : (patternOf b k).sum = k := by
  simp [patternOf]

theorem pattern_bits (b k : Nat) : ∀ n ∈ patternOf b k, n ≤ 1 := by
  intro n h
  rcases List.mem_append.mp h with one | two <;>
    have := List.eq_of_mem_replicate (by assumption : n ∈ List.replicate _ _) <;> omega

theorem raised (size : xs.length = ys.length) (low : ∀ v ∈ xs, v ≤ 1)
    (hi : ∀ v ∈ ys, v ≤ k) : ∀ v ∈ raise xs ys, v ≤ k + 1 := by
  induction xs generalizing ys with
  | nil => simp [raise]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp low
      obtain ⟨c,d⟩ := List.forall_mem_cons.mp hi
      exact List.forall_mem_cons.mpr ⟨show x+y ≤ k+1 by omega,ih (Nat.succ.inj size) b d⟩

theorem row_cost {prices : Prices} {x : Nat} (ok : Sorted (x::prices))
    (size : xs.length = ys.length) (binary : ∀ n ∈ xs, n ≤ 1)
    (capacity : ∀ n ∈ ys, n ≤ prices.length) :
    cost (x::prices) (raise xs ys) ≤ x*xs.sum + cost prices ys := by
  induction xs generalizing ys with
  | nil => simp [raise,cost]
  | cons v xs ih =>
    cases ys with
    | nil => contradiction
    | cons w ys =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp binary
      obtain ⟨c,d⟩ := List.forall_mem_cons.mp capacity
      have tail := ih (Nat.succ.inj size) b d
      have here : fee (x::prices) (v+w) ≤ x*v + fee prices w := by
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · simp only [Nat.zero_add,Nat.mul_zero]
          cases w with
          | zero => simp
          | succ w => exact front (List.pairwise_cons.mp ok).1 c
        · rw [Nat.add_comm 1,fee_cons,Nat.mul_one];exact Nat.le_refl _
      change cost _ ((v+w)::raise xs ys) ≤ _
      simp only [cost,List.map_cons,List.sum_cons,Nat.mul_add] at tail ⊢
      omega

theorem columns_ok (lengths : ∀ k ∈ ls, k ≤ b) :
    let cs := columns b ls
    cs.length = b ∧ (∀ n ∈ cs, n ≤ ls.length) ∧ mass cs + area b ls = ls.length*2^b := by
  induction ls with
  | nil =>
    have h : mass (List.replicate b 0) = 0 := by simpa using full_mass 0 b
    simp [columns,h,area]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp lengths
    obtain ⟨size,bound,eq⟩ := ih tail
    have len := (pattern_size first).trans size.symm
    rw [columns]
    refine ⟨by simp [raise,size,pattern_size first],raised len (pattern_bits b x) bound,?_⟩
    rw [mass_raise len,area_cons,List.length_cons,Nat.succ_mul]
    have := pattern_mass first
    omega

theorem columns_bill (sorted : Sorted xs) (size : ls.length = xs.length)
    (width : ∀ k ∈ ls, k ≤ b) :
    cost xs (columns b ls) ≤ pathCost xs ls := by
  induction xs generalizing ls with
  | nil =>
    have eq : ls = [] := List.length_eq_zero_iff.mp size
    subst ls
    simp [cost,columns,List.map_replicate,pathCost]
  | cons x xs ih =>
    cases ls with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp width
      obtain ⟨len,bound,_⟩ := columns_ok tail
      have next := ih (List.pairwise_cons.mp sorted).2 (Nat.succ.inj size) tail
      rw [columns,path_cons]
      rw [Nat.succ.inj size] at bound
      have le := row_cost sorted ((pattern_size head).trans len.symm) (pattern_bits b y) bound
      rw [pattern_weight] at le
      omega

def encode (weights : Prices) (bits : Nat) :=
  widths weights.length (selection weights bits)

theorem encode_ok (sorted : Sorted xs) (positive : 0 < b) (fits : xs.length ≤ 2^b) :
    Kraft xs.length b (encode xs b) :=
  kraft_of_admitted (feasible sorted positive fits).1

theorem minimum (sorted : Sorted xs) (positive : 0 < b) (ok : Kraft xs.length b ls) :
    pathCost xs (encode xs b) ≤ pathCost xs ls := by
  have upper := columns_bill sorted ok.size ok.depth
  obtain ⟨size,counts,all⟩ := columns_ok ok.depth
  rw [ok.size] at counts all
  have eligible : Admitted xs.length b (columns b ls) := by
    refine ⟨size,counts,?_⟩
    have := ok.space
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  rw [encode,reconstruction]
  exact Nat.le_trans (selection_optimal sorted positive eligible).2.2 upper

end RCompress.PrefixCode.PM
