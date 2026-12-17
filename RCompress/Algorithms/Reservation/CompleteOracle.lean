import RCompress.Algorithms.Reservation.Reservation

namespace RCompress.LZ.Reservation

/-- Enumerate decreasing subsets of the positive integers through n.
    No transition cost or optimization hypothesis participates. -/
def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let prev := subsets n
    prev ++ prev.map (fun xs => (n+1)::xs)

def schedules : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (subsets n).map (fun xs => (n+1)::xs)

variable {xs : List Nat} {n : Nat}

theorem coordinates : xs ∈ subsets n ↔ arranged xs ∧ top xs ≤ n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [subsets,arranged,top]
    | cons y ys =>
      have low : 0 ≤ top ys := Nat.zero_le _
      simp [subsets,arranged,top] at *
      omega
  | succ n ih =>
    cases xs with
    | nil => simp [subsets,ih,arranged,top]
    | cons y ys =>
      rw [subsets,List.mem_append,ih,List.mem_map]
      simp only [List.cons.injEq,ih,arranged,Bool.and_eq_true,decide_eq_true_eq]
      change (top ys < y ∧ arranged ys) ∧ y ≤ n ∨
        (∃ l, (arranged l ∧ top l ≤ n) ∧ n+1 = y ∧ l = ys) ↔
        (top ys < y ∧ arranged ys) ∧ y ≤ n+1
      grind

theorem allSteps : xs ∈ schedules n ↔ Steps n xs := by
  cases n with
  | zero =>
    constructor
    · simp [schedules]
      intro eq;subst xs;exact .zero
    · intro ok
      have := ok.height
      simp [schedules,List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)]
  | succ n =>
    cases xs with
    | nil => simp [schedules,arrangedIff,top]
    | cons y ys =>
      rw [schedules,List.mem_map,arrangedIff,arranged]
      simp only [List.cons.injEq,coordinates,Bool.and_eq_true,decide_eq_true_eq]
      change (∃ a, (arranged a ∧ top a ≤ n) ∧ n+1 = y ∧ a = ys) ↔
        (top ys < y ∧ arranged ys) ∧ y = n+1
      grind

theorem costSubsets (n : Nat) : (subsets n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [subsets,List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem costUniverse (n : Nat) : (schedules n).length = 2^(n-1) := by
  cases n with
  | zero => rfl
  | succ n => rw [schedules,List.length_map,costSubsets,Nat.add_sub_cancel]

end RCompress.LZ.Reservation
