import RCompress.Algorithms.Reservation.DominatingPolicy

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

def pick (s : Shape) (v budget : Nat) :=
  ((eligible s v budget).minOn? Point.excess).map (retrieve s v)

def BestUnder (p : Budget) (v budget : Nat) (xs : List Nat) :=
  Valid p v xs ∧ xs.sum ≤ budget ∧ ∀ ys, Valid p v ys → ys.sum ≤ budget →
    loss p v xs ≤ loss p v ys ∧ (loss p v ys ≤ loss p v xs → xs.sum ≤ ys.sum)

variable {s : Shape} {p : Budget} {v budget : Nat} {xs : List Nat}

theorem picked (ok : Applies p s) (possible : ∃ ys, Valid p v ys ∧ ys.sum ≤ budget) :
    ∃ xs, pick s v budget = some xs ∧ BestUnder p v budget xs ∧ Efficient p v xs := by
  have ne := (present ok v budget).mpr possible
  let q := (eligible s v budget).minOn Point.excess ne
  have hit : q ∈ eligible s v budget := List.minOn_mem
  simp only [eligible,List.mem_filter,decide_eq_true_eq] at hit
  have ⟨eff,paid,value⟩ := read ok hit.1
  refine ⟨retrieve s v q,?_,⟨eff.1,Nat.le_trans (Nat.le_of_eq paid) hit.2,?_⟩,eff⟩
  · rw [pick,List.minOn?_eq_some_minOn ne];rfl
  intro ys valid small
  obtain ⟨c,mem,cheap,low⟩ := covered ok valid
  have bound : q.excess ≤ c.excess := List.apply_minOn_le_of_mem
    (show c ∈ eligible s v budget by
      simp only [eligible,List.mem_filter,decide_eq_true_eq]
      exact ⟨mem,Nat.le_trans cheap small⟩)
  refine ⟨Nat.le_trans (Nat.le_of_eq value) (Nat.le_trans bound low),?_⟩
  intro le
  rcases Nat.le_total ys.sum (retrieve s v q).sum with lower|higher
  · exact Nat.le_of_eq (eff.2 _ valid lower le).1.symm
  · exact higher

theorem omitted (ok : Applies p s) (v budget : Nat) :
    pick s v budget = none ↔ ¬∃ xs, Valid p v xs ∧ xs.sum ≤ budget := by
  constructor
  · intro no yes
    obtain ⟨xs,found,_⟩ := picked ok yes
    rw [no] at found
    contradiction
  · intro no
    have empty := Decidable.not_not.mp (mt (present ok v budget).mp no)
    rw [pick,empty];rfl

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
