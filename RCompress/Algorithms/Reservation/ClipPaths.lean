import RCompress.Algorithms.Reservation.ExtensionLimit

namespace RCompress.LZ.Reservation

def clip (n : Nat) : List Nat → List Nat
  | [] => []
  | _::xs => if n ≤ top xs then clip n xs else n::xs

variable {p : Budget} {x n : Nat} {xs : List Nat}

/-- Removing later allocations cannot harm earlier budgets. The last
    remaining reservation can also be shrunk to the exact new ceiling. -/
theorem cut (ok : Valid p x xs) (le : n ≤ x) :
    Valid p n (clip n xs) ∧ (clip n xs).sum + (x-n) ≤ xs.sum := by
  induction xs generalizing x with
  | nil =>
    have e : 0 = x := ok.1.last
    have z : n = 0 := by omega
    subst n
    exact ⟨start _,by simp [← e,clip]⟩
  | cons y ys ih =>
    have eq : y = x := ok.1.last
    subst x
    obtain ⟨before,step⟩ := prior ok
    rw [clip,List.sum_cons]
    split
    next early =>
      obtain ⟨live,small⟩ := ih before early
      exact ⟨live,by omega⟩
    next later =>
      have edge := truncate step le (Nat.lt_of_not_ge later)
      exact ⟨more before edge,by rw [List.sum_cons];omega⟩

def Best (p : Budget) (x : Nat) (xs : List Nat) :=
  Valid p x xs ∧ ∀ ys, Valid p x ys → xs.sum ≤ ys.sum

theorem origin (p : Budget) : Best p 0 [] := ⟨start _,fun _ _ => Nat.zero_le _⟩

theorem increasing {y : Nat} (chosen : Best p n xs) {ys : List Nat}
    (valid : Valid p y ys) (le : n ≤ y) : xs.sum + (y-n) ≤ ys.sum := by
  have lower := cut valid le
  exact Nat.le_trans (Nat.add_le_add_right (chosen.2 _ lower.1) _) lower.2

theorem monotoneExistence {y : Nat} {ys : List Nat} (valid : Valid p y ys)
    (le : n ≤ y) : ∃ earlier, Valid p n earlier := ⟨_,(cut valid le).1⟩

end RCompress.LZ.Reservation
