import RCompress.Algorithms.Reservation.EarliestExtension

namespace RCompress.LZ.Reservation

namespace Plan

/-- Entry at index i records the least cumulative replacement cost at
    ceiling i and the previous reservation on its unique optimal path. -/
structure Cell where
  spent : Nat
  parent : Nat
  deriving DecidableEq, Repr

abbrev Table := Array Cell

def entry (xs : List Nat) : Cell := ⟨xs.sum,top xs.tail⟩

def row (t : Table) (i : Nat) := t[i]?.getD (entry [])

def Correct (p : Budget) (t : Table) :=
  ∀ i, i < t.size → ∃ xs, Best p i xs ∧ row t i = entry xs

def seed : Table := #[entry []]

variable {p : Budget} {i : Nat} {t : Table} {xs : List Nat}

theorem initial (p : Budget) : Correct p seed := by
  intro i h
  have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i < 1 from h))
  subst i
  exact ⟨[],origin p,rfl⟩

theorem exactEntry (ok : Correct p t) (inside : i < t.size) (best : Best p i xs) :
    row t i = entry xs := by
  obtain ⟨ys,chosen,eq⟩ := ok _ inside
  rwa [unique best chosen]

theorem prices (ok : Correct p t) (inside : i < t.size) :
    i ≤ (row t i).spent ∧ (0 < i → (row t i).parent < i) := by
  obtain ⟨xs,best,eq⟩ := ok _ inside
  rw [eq]
  refine ⟨best.1.1.cost,?_⟩
  intro pos
  cases xs with
  | nil =>
    have z : 0 = i := best.1.1.last
    omega
  | cons x xs =>
    have eq : x = i := best.1.1.last
    subst x
    exact (prior best.1).2.1

theorem ordered {j : Nat} (ok : Correct p t) (lo : i < j) (hi : j < t.size) :
    (row t i).spent + (j-i) ≤ (row t j).spent := by
  obtain ⟨xs,best,eq⟩ := ok _ (Nat.lt_trans lo hi)
  obtain ⟨ys,endBest,eq'⟩ := ok _ hi
  rw [eq,eq']
  exact increasing best endBest.1 (Nat.le_of_lt lo)

end Plan

end RCompress.LZ.Reservation
