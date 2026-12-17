import RCompress.Algorithms.Reservation.AffordableRow

namespace RCompress.LZ.Reservation

namespace Plan

structure Answer where
  index : Nat
  cost : Nat
  probes : Nat
  deriving DecidableEq, Repr

/-- A tail-recursive scan. The size sentinel denotes exhaustion.
    On a hit carry the price through to the append operation. -/
def seek (p : Budget) (t : Table) (i seen : Nat) : Nat → Answer
  | 0 => ⟨i,0,seen⟩
  | k+1 =>
    let paid := (row t i).spent
    if t.size ≤ reach p i paid then ⟨i,paid,seen+1⟩
    else seek p t (i+1) (seen+1) k

structure Search (p : Budget) (t : Table) (i seen : Nat) (a : Answer) : Prop where
  first : i ≤ a.index
  bound : a.index ≤ t.size
  skipped : Skipped p t.size i a.index
  hit : a.index < t.size → Leads p a.index t.size ∧ a.cost = (row t a.index).spent
  charge : a.probes = seen + (a.index-i) + if a.index < t.size then 1 else 0

variable {p : Budget} {t : Table} {i seen k : Nat}

theorem search (ok : Correct p t) (lim : i+k = t.size) :
    Search p t i seen (seek p t i seen k) := by
  induction k generalizing i seen with
  | zero =>
    rw [seek]
    exact ⟨Nat.le_refl _,by dsimp only;omega,Skipped.refl p _ i,fun h => by dsimp only at h;omega,
      by dsimp only;rw [ite_eq_right (by omega)];omega⟩
  | succ k ih =>
    have lt : i < t.size := by omega
    rw [seek]
    split
    next yes =>
      have lead := (probe ok lt).mp (by simpa only [test,decide_eq_true_eq] using yes)
      exact ⟨Nat.le_refl _,Nat.le_of_lt lt,Skipped.refl p _ i,fun _ => ⟨lead,rfl⟩,
        by dsimp only;rw [ite_eq_left lt];omega⟩
    next no =>
      have bad : ¬test p t i := by simpa only [test,decide_eq_true_eq] using no
      have failed : Skipped p t.size i (i+1) := by
        intro j lo hi
        have eq : j = i := by omega
        subst j
        exact excluded ok lt bad _ (Nat.le_refl _)
      have rest := ih (i := i+1) (seen := seen+1) (by omega)
      refine ⟨Nat.le_trans (Nat.le_succ _) rest.first,rest.bound,failed.trans rest.skipped,
        rest.hit,?_⟩
      rw [rest.charge]
      have := rest.first
      omega

end Plan

end RCompress.LZ.Reservation
