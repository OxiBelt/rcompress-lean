import Std

namespace RCompress.Probes

def sorted (xs : List Nat) := xs.mergeSort (fun a b => decide (a ≤ b))

theorem same (xs : List Nat) : (sorted xs).Perm xs := List.mergeSort_perm ..

theorem ordered (xs : List Nat) : (sorted xs).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
    (by simp;intros;omega) (by simp;intros;omega) xs).imp fun e => of_decide_eq_true e

variable {xs ys : List Nat} {k : Nat}

theorem addLast (ok : k < xs.length) :
    (xs.take (k+1)).sum = (xs.take k).sum + xs[k] := by
  rw [List.take_add_one,List.sum_append,List.getElem?_eq_getElem ok]
  rfl

theorem cheapest (chose : ys.Sublist xs) (order : xs.Pairwise (· ≤ ·))
    (le : k ≤ ys.length) : (xs.take k).sum ≤ ys.sum := by
  induction chose generalizing k with
  | slnil => simp
  | @cons l t a pick ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    cases k with
    | zero => simp
    | succ k =>
      have e := ih rest le
      have fit : k < t.length := Nat.lt_of_lt_of_le le pick.length_le
      have := first t[k] (List.mem_of_getElem rfl)
      rw [addLast fit] at e
      rw [List.take_succ_cons,List.sum_cons];omega
  | cons_cons a pick ih =>
    cases k with
    | zero => simp
    | succ k =>
      have e := ih (List.pairwise_cons.mp order).2 (by simpa using le : k ≤ _)
      rw [List.take_succ_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add_left e _

def price (xs : List Nat) (k : Nat) := ((sorted xs).take k).sum

theorem minimum (chose : ys.Sublist xs) (le : k ≤ ys.length) : price xs k ≤ ys.sum := by
  obtain ⟨zs,perm,sub⟩ := List.exists_perm_sublist chose (same xs).symm
  rw [← perm.sum_nat]
  exact cheapest sub (ordered xs) (by rwa [perm.length_eq])

theorem feasible (le : k ≤ xs.length) :
    ∃ ys : List Nat, ys.Sublist xs ∧ ys.length = k ∧ ys.sum = price xs k := by
  obtain ⟨ys,perm,sub⟩ := List.exists_perm_sublist (List.take_sublist k _) (same xs)
  exact ⟨ys,sub,by rw [perm.length_eq,List.length_take,(same xs).length_eq,Nat.min_eq_left le],
    perm.sum_nat⟩

theorem efficient (positive : ∀ a ∈ xs, 0 < a) (chose : ys.Sublist xs)
    (asMany : k ≤ ys.length) (cheap : ys.sum ≤ price xs k) :
    ys.length = k ∧ ys.sum = price xs k := by
  have eq := Nat.le_antisymm cheap (minimum chose asMany)
  refine ⟨?_,eq⟩
  by_cases more : k < ys.length
  · have bound := minimum chose (k := k+1) more
    have fit : k < (sorted xs).length := by
      rw [(same xs).length_eq];exact Nat.lt_of_lt_of_le more chose.length_le
    have := positive (sorted xs)[k] ((same xs).mem_iff.mp (List.mem_of_getElem rfl))
    unfold price at eq bound
    rw [addLast fit] at bound
    omega
  · omega

end RCompress.Probes
