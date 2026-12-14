import Std

namespace RCompress.Marginal

/-- Select at most k of the listed nonnegative benefits. Sublist
    semantics preserve multiplicity and order, allowing any subset
    of the positions. -/
def Attains (xs : List Nat) (k value : Nat) :=
  ∃ ys : List Nat, ys.Sublist xs ∧ ys.length ≤ k ∧ ys.sum = value

def surplus (t : Nat) (xs : List Nat) := (xs.map (·-t)).sum
def above (t : Nat) (xs : List Nat) := xs.countP (fun g => t < g)

def dual (t k : Nat) (xs : List Nat) := t*k + surplus t xs

variable {xs ys : List Nat} {k t a : Nat}

theorem weak (sub : ys.Sublist xs) (t : Nat) : ys.sum ≤ dual t ys.length xs := by
  unfold dual
  induction sub with
  | slnil => simp
  | @cons x as bs _ ih =>
    rw [surplus,List.map_cons,List.sum_cons,← surplus];omega
  | @cons_cons x as bs _ ih =>
    simp only [surplus,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem upper (ok : Attains xs k a) (t : Nat) : a ≤ dual t k xs := by
  obtain ⟨ys,sub,le,rfl⟩ := ok
  exact Nat.le_trans (weak sub t) (Nat.add_le_add_right (Nat.mul_le_mul_left t le) _)

theorem more (xs : List Nat) (t : Nat) :
    surplus t xs = surplus (t+1) xs + above t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [surplus,above,List.countP_cons,List.map_cons,List.sum_cons,decide_eq_true_eq] at *
    split <;> omega

theorem equal (xs : List Nat) (t : Nat) :
    above t xs = above (t+1) xs + xs.count (t+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [above,List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq] at *
    repeat' first | omega | split

/-- Take every strict benefit above t. Reserve room for exactly
    q ties (zero-valued ties are never useful). -/
def use (t q g : Nat) := decide (t < g ∨ (g = t ∧ 0 < t ∧ 0 < q))
def step (t q g : Nat) := if g = t then q-1 else q

def mark (t : Nat) (q : Nat) : List Nat → List Bool
  | [] => []
  | g::xs => use t q g :: mark t (step t q g) xs

def select : List Nat → List Bool → List Nat
  | x::xs,b::bs => if b then x :: select xs bs else select xs bs
  | _,_ => []

def chosen (t q : Nat) (xs : List Nat) := select xs (mark t q xs)

theorem marked (t q : Nat) (xs : List Nat) : (mark t q xs).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [mark,List.length_cons,List.length_cons,ih]

theorem chosen_cons (t q g : Nat) (xs : List Nat) :
    chosen t q (g::xs) =
      let rest := chosen t (step t q g) xs
      if use t q g then g::rest else rest := by rw [chosen,mark,select];rfl

theorem sub (t q : Nat) (xs : List Nat) : (chosen t q xs).Sublist xs := by
  induction xs generalizing q with
  | nil => exact .slnil
  | cons g xs ih =>
    rw [chosen_cons]
    dsimp only;split
    next => exact .cons_cons g (ih _)
    next => exact .cons g (ih _)

end RCompress.Marginal
