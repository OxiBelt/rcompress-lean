import RCompress.Algorithms.Reservation.RegretObjective

namespace RCompress.LZ.Reservation

namespace Regret

/-- Exhaustively minimize the worst excess, then minimize the full
    price among all histories attaining that loss. -/
def least (p : Budget) (v : Nat) :=
  loss p v (((candidates p v).minOn? (loss p v)).getD [])

def finalists (p : Budget) (v : Nat) :=
  let cap := least p v
  (candidates p v).filter (fun xs => decide (loss p v xs ≤ cap))

def exhaustive (p : Budget) (v : Nat) := (finalists p v).minOn? List.sum

variable {p : Budget} {v : Nat} {xs ys : List Nat}

theorem finalist : xs ∈ finalists p v ↔ Valid p v xs ∧ loss p v xs ≤ least p v := by
  simp only [finalists,List.mem_filter,candidateIff,decide_eq_true_eq]

theorem leastLoss (ready : ∃ xs, Valid p v xs) :
    (∃ xs, Valid p v xs ∧ loss p v xs = least p v) ∧
      ∀ ys, Valid p v ys → least p v ≤ loss p v ys := by
  obtain ⟨xs,ok⟩ := ready
  have ne := List.ne_nil_of_mem (candidateIff.mpr ok)
  rw [least,List.minOn?_eq_some_minOn ne]
  refine ⟨⟨_,candidateIff.mp (List.minOn_mem (f := loss p v) (h := ne)),rfl⟩,?_⟩
  exact fun _ valid => List.apply_minOn_le_of_mem (candidateIff.mpr valid)

theorem attainedWinner (ready : ∃ xs, Valid p v xs) :
    ∃ xs, exhaustive p v = some xs ∧ Winner p v xs := by
  obtain ⟨⟨ys,valid,exactFee⟩,limit⟩ := leastLoss ready
  have ne := List.ne_nil_of_mem (finalist.mpr ⟨valid,Nat.le_of_eq exactFee⟩)
  have member := finalist.mp (List.minOn_mem (f := List.sum) (h := ne))
  refine ⟨_,List.minOn?_eq_some_minOn ne,member.1,?_⟩
  intro zs legal
  refine ⟨Nat.le_trans member.2 (limit _ legal),?_⟩
  intro low
  exact List.apply_minOn_le_of_mem (finalist.mpr ⟨legal,Nat.le_trans low member.2⟩)

theorem absent : exhaustive p v = none ↔ ¬∃ xs, Valid p v xs := by
  constructor
  · intro no feasible
    obtain ⟨xs,eq,_⟩ := attainedWinner feasible
    rw [no] at eq
    contradiction
  · intro missing
    have nil : finalists p v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun _ mem => missing ⟨_,(finalist.mp mem).1⟩
    rw [exhaustive,nil];rfl

end Regret

end RCompress.LZ.Reservation
