import RCompress.Cost.PivotWords

namespace RCompress.CRC.Pivot

def reach (first limit : Nat) (symmetric : Bool) (h : Nat) : Plan :=
  ⟨first,limit,if symmetric then h else 0,h⟩

theorem relax {a b : Nat} (le : a ≤ b) (first limit : Nat) (symmetric : Bool) :
    quote (reach first limit symmetric b) ≤ quote (reach first limit symmetric a) := by
  rw [← (achieved (reach first limit symmetric a)).2]
  apply lower
  intro d r live q lo hi
  obtain ⟨j,mem,near⟩ :=
    (achieved (reach first limit symmetric a)).1 d r live q lo hi
  refine ⟨j,mem,?_⟩
  simp only [RCompress.Pivot.Grid.near,Plan.row,reach] at *
  cases symmetric <;> simp at near ⊢ <;> omega

theorem empty (first limit : Nat) (symmetric : Bool) :
    quote (reach first limit symmetric limit) = 0 := by
  have eq : extent (reach first limit symmetric limit) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_succ_self _)
  rw [quote,eq];rfl

def bisect (test : Nat → Bool) (a b : Nat) : Nat × Nat :=
  if b ≤ a then (a,0) else
    let mid := (a+b)/2
    let x := if test mid then bisect test a mid else bisect test (mid+1) b
    (x.1,x.2+1)
termination_by b-a
decreasing_by all_goals omega

theorem least {test : Nat → Bool} (mono : ∀ i j, i ≤ j → test i = true → test j = true)
    {a b : Nat} (le : a ≤ b) (hi : test b = true) :
    let x := (bisect test a b).1
    test x = true ∧ ∀ i, a ≤ i → test i = true → x ≤ i := by
  rw [bisect];split
  next h =>
    rw [show a = b by omega]
    exact ⟨hi,fun _ le _ => le⟩
  next h =>
    dsimp only
    split
    next yes => exact least mono (by omega : a ≤ (a+b)/2) yes
    next no =>
      have ok := least mono (by omega : (a+b)/2+1 ≤ b) hi
      refine ⟨ok.1,fun i _ pass => ok.2 i ?_ pass⟩
      exact Nat.lt_of_not_ge (fun e => no (mono _ _ e pass))
termination_by b-a
decreasing_by all_goals omega

theorem tests (test : Nat → Bool) {a b k : Nat} (le : a ≤ b) (width : b-a+1 ≤ 2^k) :
    (bisect test a b).2 ≤ k := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at width
    rw [bisect,ite_eq_left (by omega : b ≤ a)]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ] at width
    rw [bisect];split
    next => exact Nat.zero_le _
    next =>
      dsimp only
      split
      · exact Nat.succ_le_succ (ih (by omega) (by omega))
      · exact Nat.succ_le_succ (ih (by omega) (by omega))

def pick (first limit : Nat) (symmetric : Bool) (slots : Nat) :=
  bisect (fun h => quote (reach first limit symmetric h) ≤ slots) 0 limit

theorem best (first limit : Nat) (symmetric : Bool) (slots : Nat) :
    let h := (pick first limit symmetric slots).1
    quote (reach first limit symmetric h) ≤ slots ∧
    ∀ i a, Suits (reach first limit symmetric i) a → cost limit a ≤ slots → h ≤ i := by
  have ok := least (test := fun h => quote (reach first limit symmetric h) ≤ slots)
    (fun i j le hi => by
      simp only [decide_eq_true_eq] at hi ⊢
      exact Nat.le_trans (relax le first limit symmetric) hi)
    (Nat.zero_le limit) (by simp [empty])
  exact ⟨of_decide_eq_true ok.1,fun i a valid paid => ok.2 i (Nat.zero_le _)
    (decide_eq_true (Nat.le_trans (lower valid) paid))⟩

theorem nine (first : Nat) (symmetric : Bool) (slots : Nat) :
    (pick first 258 symmetric slots).2 ≤ 9 :=
  tests _ (Nat.zero_le _) (by decide)

end RCompress.CRC.Pivot
