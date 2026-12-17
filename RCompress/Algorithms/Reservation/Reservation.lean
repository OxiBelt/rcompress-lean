import RCompress.Spec.LZ

namespace RCompress.LZ.Reservation

/-- A plan is stored newest capacity first. Zero is the implicit
    unallocated state, so it makes no entry in the list. -/
inductive Steps : Nat → List Nat → Prop where
  | zero : Steps 0 []
  | more {x y : Nat} {xs : List Nat} : Steps x xs → x < y → Steps y (y::xs)

def top (xs : List Nat) := xs.headD 0

def arranged : List Nat → Bool
  | [] => true
  | y::xs => top xs < y && arranged xs

variable {x y v : Nat} {xs : List Nat}

theorem Steps.last (h : Steps v xs) : top xs = v := by cases h <;> rfl

theorem Steps.height (h : Steps v xs) : xs.length ≤ v := by
  induction h with
  | zero => exact Nat.le_refl _
  | more _ _ ih => rw [List.length_cons];omega

theorem Steps.cost (h : Steps v xs) : v ≤ xs.sum := by
  cases h with
  | zero => exact Nat.le_refl _
  | more => rw [List.sum_cons];omega

theorem Steps.strict (h : Steps v xs) : xs.Pairwise (· > ·) ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ v := by
  induction h with
  | zero => simp
  | @more x y xs prev lt ih =>
    rw [List.pairwise_cons,List.forall_mem_cons]
    exact ⟨⟨fun z mem => Nat.lt_of_le_of_lt (ih.2 z mem).2 lt,ih.1⟩,⟨by omega,Nat.le_refl _⟩,
      fun z mem => ⟨(ih.2 z mem).1,Nat.le_trans (ih.2 z mem).2 (Nat.le_of_lt lt)⟩⟩

theorem arrangedIff (v : Nat) (xs : List Nat) :
    Steps v xs ↔ arranged xs ∧ top xs = v := by
  constructor
  · intro ok
    refine ⟨?_,ok.last⟩
    induction ok with
    | zero => rfl
    | more prev lt ih => simp [arranged,prev.last,lt,ih]
  · rintro ⟨valid,rfl⟩
    induction xs with
    | nil => exact .zero
    | cons y xs ih =>
      rw [arranged,Bool.and_eq_true,decide_eq_true_eq] at valid
      exact .more (ih valid.2) valid.1

end RCompress.LZ.Reservation
