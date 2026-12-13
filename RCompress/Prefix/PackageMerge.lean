import Std

/-!
Stable, tagged merge of two sorted price lists. Keep a bit for each
left source. Decoding the number selected on each side needs no
object identity for tied items.
-/
namespace RCompress.PrefixCode.PM

abbrev Prices := List Nat

def Sorted (xs : Prices) := xs.Pairwise (· ≤ ·)

def fee (xs : Prices) (k : Nat) := (xs.take k).sum

structure Merge where
  values : Prices
  mask : List Bool

def Merge.push (r : Merge) (v : Nat) (left : Bool) : Merge :=
  ⟨v :: r.values,left :: r.mask⟩

def merge : Prices → Prices → Merge
  | [],ys => ⟨ys,List.replicate ys.length false⟩
  | x::xs,[] => ⟨x::xs,List.replicate (xs.length+1) true⟩
  | x::xs,y::ys =>
    if x ≤ y then (merge xs (y::ys)).push x true
    else (merge (x::xs) ys).push y false
termination_by xs ys => xs.length+ys.length
decreasing_by all_goals subst_vars; simp <;> omega

variable {xs ys : Prices} {i j k v : Nat}

@[simp] theorem fee_zero (xs : Prices) : fee xs 0 = 0 := rfl
@[simp] theorem fee_nil (k : Nat) : fee [] k = 0 := by simp [fee]
@[simp] theorem fee_cons (v : Nat) (xs : Prices) (k : Nat) :
    fee (v::xs) (k+1) = v + fee xs k := rfl

theorem next_price (live : k < xs.length) : fee xs (k+1) = fee xs k + xs[k] := by
  rw [fee,fee,List.take_succ_eq_append_getElem live,List.sum_append,List.sum_singleton]

theorem fee_mono (xs : Prices) (le : i ≤ j) : fee xs i ≤ fee xs j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases same : i = j+1
    · simp [same]
    have lower := ih (by omega)
    by_cases live : j < xs.length
    · rw [next_price live];omega
    · simpa [fee,List.take_of_length_le (Nat.le_of_not_gt live),
        List.take_of_length_le (by omega : xs.length ≤ j+1)] using lower

theorem front (low : ∀ x ∈ xs, v ≤ x) (here : k < xs.length) :
    v + fee xs k ≤ fee xs (k+1) := by
  have := low _ (List.getElem_mem here)
  rw [next_price here];omega

theorem fields (xs ys : Prices) :
    (merge xs ys).values.length = xs.length+ys.length ∧
    (merge xs ys).mask.length = xs.length+ys.length ∧
    ∀ v ∈ (merge xs ys).values, v ∈ xs ∨ v ∈ ys := by
  rw [merge.eq_def]
  split
  · simp
  · simp
  next x xs y ys =>
    split
    · obtain ⟨size,len,mem⟩ := fields xs (y::ys)
      simp only [Merge.push,List.length_cons,List.mem_cons] at *
      exact ⟨by omega,by omega,by grind⟩
    · obtain ⟨size,len,mem⟩ := fields (x::xs) ys
      simp only [Merge.push,List.length_cons,List.mem_cons] at *
      exact ⟨by omega,by omega,by grind⟩
termination_by xs.length+ys.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem sorted {xs ys : Prices} (a : Sorted xs) (b : Sorted ys) : Sorted (merge xs ys).values := by
  rw [merge.eq_def]
  split
  · exact b
  · exact a
  next x xs y ys =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp a
    obtain ⟨right,rest⟩ := List.pairwise_cons.mp b
    split
    next le =>
      refine List.pairwise_cons.mpr ⟨?_,sorted tail b⟩
      intro v mem
      rcases (fields xs (y::ys)).2.2 v mem with h | h
      · exact left _ h
      · rcases List.mem_cons.mp h with rfl | later
        · exact le
        · exact Nat.le_trans le (right _ later)
    next gt =>
      refine List.pairwise_cons.mpr ⟨?_,sorted a rest⟩
      intro v mem
      rcases (fields (x::xs) ys).2.2 v mem with h | h
      · rcases List.mem_cons.mp h with rfl | later
        · omega
        · have := left _ later;omega
      · exact right _ h
termination_by xs.length+ys.length
decreasing_by all_goals subst_vars; simp <;> omega

def Merge.left (u : Merge) (k : Nat) := (u.mask.take k).count true

theorem prefix_sum (xs ys : Prices) (k : Nat) (fit : k ≤ xs.length + ys.length) :
    let u := merge xs ys
    let i := u.left k
    i ≤ k ∧ i ≤ xs.length ∧ k-i ≤ ys.length ∧ fee u.values k = fee xs i + fee ys (k-i) := by
  induction k generalizing xs ys with
  | zero => simp [Merge.left]
  | succ k ih =>
    cases xs with
    | nil =>
      simp [merge,Merge.left,List.take_replicate,List.count_replicate]
      simpa using fit
    | cons x xs =>
      cases ys with
      | nil =>
        have le : k+1 ≤ xs.length+1 := by simpa using fit
        simp [merge,Merge.left,List.take_replicate,le,Nat.min_eq_left le]
      | cons y ys =>
        rw [merge]
        simp only [List.length_cons] at fit
        split
        next left =>
          have old := ih xs (y::ys) (by simp only [List.length_cons];omega)
          simp only [Merge.push,Merge.left,List.take_succ_cons,List.count_cons,
            List.length_cons,BEq.rfl,↓reduceIte,Nat.add_sub_add_right,fee_cons] at old ⊢
          omega
        next right =>
          have old := ih (x::xs) ys (by simp only [List.length_cons];omega)
          let i := (merge (x::xs) ys).left k
          have rest : k+1-i = k-i+1 := by have : i ≤ k := old.1;omega
          simp only [Merge.push,Merge.left,List.take_succ_cons,List.count_cons,
            List.length_cons,show (false == true) = false by decide,Bool.false_eq_true,↓reduceIte,
            Nat.add_zero,fee_cons] at old ⊢
          unfold i Merge.left at rest
          rw [rest,fee_cons]
          omega

theorem merge_optimal (a : Sorted xs) (b : Sorted ys)
    (left : i ≤ xs.length) (right : j ≤ ys.length) (count : k = i+j) :
    fee (merge xs ys).values k ≤ fee xs i + fee ys j := by
  induction k generalizing xs ys i j with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp [merge,show i = 0 by simpa using left,show k+1 = j by simp at left;omega]
    | cons x xs =>
      cases ys with
      | nil => simp [merge,show k+1 = i by simp at right;omega]
      | cons y ys =>
        obtain ⟨hx,sx⟩ := List.pairwise_cons.mp a
        obtain ⟨hy,sy⟩ := List.pairwise_cons.mp b
        rw [merge]
        split
        next small =>
          change fee (x :: _) (k+1) ≤ _
          rw [fee_cons]
          cases i with
          | zero =>
            have all : ∀ u ∈ y::ys, x ≤ u := List.forall_mem_cons.mpr
              ⟨small,fun v h => Nat.le_trans small (hy v h)⟩
            have r := ih sx b (Nat.zero_le _) (show k ≤ (y::ys).length by omega) (Nat.zero_add k).symm
            have prev := front all (show k < (y::ys).length by omega)
            simp only [fee_zero] at r ⊢
            rw [show j = k+1 by omega]
            omega
          | succ i =>
            have r := ih sx b (Nat.le_of_succ_le_succ left) right (by omega)
            rw [fee_cons]
            omega
        next larger =>
          change fee (y :: _) (k+1) ≤ _
          rw [fee_cons]
          cases j with
          | zero =>
            have less := Nat.le_of_lt (Nat.lt_of_not_ge larger)
            have all : ∀ u ∈ x::xs, y ≤ u := List.forall_mem_cons.mpr
              ⟨less,fun v h => Nat.le_trans less (hx v h)⟩
            have r := ih a sy (show k ≤ (x::xs).length by omega) (Nat.zero_le _) rfl
            have prev := front all (show k < (x::xs).length by omega)
            simp only [fee_zero] at r ⊢
            rw [show i = k+1 by omega]
            omega
          | succ j =>
            have r := ih a sy left (Nat.le_of_succ_le_succ right) (by omega)
            rw [fee_cons]
            omega

end RCompress.PrefixCode.PM
