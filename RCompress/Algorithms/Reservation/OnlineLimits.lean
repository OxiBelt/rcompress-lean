import RCompress.Algorithms.Reservation.DemandPrices

namespace RCompress.LZ.Reservation

def Bill.within (b a : Bill) := b.held ≤ a.held ∧ b.peak ≤ a.peak ∧ b.writes ≤ a.writes

instance (b a : Bill) : Decidable (b.within a) := by unfold Bill.within;infer_instance

structure Budget where
  cap : Nat → Bill
  monotone : ∀ {i j}, i ≤ j → (cap i).within (cap j)

/-- Direct requirement for each positive stopping length. -/
def Valid (p : Budget) (v : Nat) (xs : List Nat) :=
  Steps v xs ∧ ∀ n, 0 < n → n ≤ v → (atDemand n xs).within (p.cap n)

def Can (p : Budget) (x paid y : Nat) :=
  x < y ∧ (Bill.mk y (x+y) (paid+y)).within (p.cap (x+1))

instance (p : Budget) (x paid y : Nat) : Decidable (Can p x paid y) := by unfold Can;infer_instance

variable {p : Budget} {x y : Nat} {xs : List Nat}

theorem start (p : Budget) : Valid p 0 [] := ⟨.zero,by intros;omega⟩

theorem more (prev : Valid p x xs) (room : Can p x xs.sum y) :
    Valid p y (y::xs) := by
  refine ⟨.more prev.1 room.1,?_⟩
  intro n pos le
  by_cases early : n ≤ x
  · rw [atDemand,prev.1.last,ite_eq_left early]
    exact prev.2 n pos early
  · rw [issued prev.1 (Nat.lt_of_not_ge early)]
    have lift := p.monotone (Nat.lt_of_not_ge early : x+1 ≤ n)
    exact ⟨Nat.le_trans room.2.1 lift.1,Nat.le_trans room.2.2.1 lift.2.1,
      Nat.le_trans room.2.2.2 lift.2.2⟩

theorem prior (ok : Valid p y (y::xs)) :
    Valid p (top xs) xs ∧ Can p (top xs) xs.sum y := by
  obtain ⟨order,all⟩ := ok
  cases order with
  | @more x _ _ path lt =>
    rw [path.last]
    refine ⟨⟨path,?_⟩,lt,?_⟩
    · intro n pos le
      have yes := all n pos (by omega)
      rwa [atDemand,path.last,ite_eq_left le] at yes
    · have yes := all (x+1) (by omega) lt
      rwa [issued path (Nat.lt_succ_self x)] at yes

def accepts (p : Budget) : List Nat → Bool
  | [] => true
  | y::xs => decide (Can p (top xs) xs.sum y) && accepts p xs

theorem acceptsIff (p : Budget) (xs : List Nat) :
    accepts p xs ↔ Valid p (top xs) xs := by
  induction xs with
  | nil => exact iff_of_true rfl (start p)
  | cons y xs ih =>
    rw [accepts,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun h => more h.2 h.1,fun h => (prior h).symm⟩

end RCompress.LZ.Reservation
