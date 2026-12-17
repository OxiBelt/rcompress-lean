import RCompress.Algorithms.Reservation.OptimalEntry

namespace RCompress.LZ.Reservation

namespace Plan

/-- A probe reads one cell. Its caller ensures i is an earlier capacity. -/
def test (p : Budget) (t : Table) (i : Nat) : Bool :=
  decide (t.size ≤ reach p i (row t i).spent)

def Skipped (p : Budget) (y a b : Nat) :=
  ∀ i, a ≤ i → i < b → ¬ Leads p i y

variable {p : Budget} {t : Table} {i j y z a b c : Nat}

theorem probe (ok : Correct p t) (lt : i < t.size) :
    test p t i ↔ Leads p i t.size := by
  obtain ⟨xs,best,eq⟩ := ok _ lt
  rw [test,decide_eq_true_eq,eq,pivot best,affordable,and_iff_right lt]
  rfl

theorem excluded (ok : Correct p t) (lt : i < t.size) (miss : ¬test p t i) :
    ∀ z, t.size ≤ z → ¬Leads p i z := by
  rintro z room ⟨xs,valid,yes⟩
  exact miss ((probe ok lt).mpr ⟨xs,valid,truncate yes room lt⟩)

theorem Skipped.refl (p : Budget) (y i : Nat) : Skipped p y i i :=
  fun _ _ _ => by omega

theorem Skipped.trans (l : Skipped p y a b) (r : Skipped p y b c) :
    Skipped p y a c := by
  intro x lo hi
  by_cases before : x < b
  · exact l x lo before
  · exact r x (Nat.le_of_not_gt before) hi

theorem Skipped.later (old : Skipped p y a b) (room : b ≤ y) (grow : y ≤ z) :
    Skipped p z a b := by
  rintro i lo hi ⟨xs,valid,step⟩
  exact old _ lo hi ⟨_,valid,truncate step grow (by omega)⟩

end Plan

end RCompress.LZ.Reservation
