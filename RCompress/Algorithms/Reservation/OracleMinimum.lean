import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.EarliestExtension
import RCompress.Algorithms.Reservation.PriceConstraints

namespace RCompress.LZ.Reservation

/-- Price every stopping position directly, without calling the local
    affordability test used by the optimizer. -/
def candidates (p : Budget) (v : Nat) :=
  (schedules v).filter (fun xs =>
    (List.range' 1 v).all (fun n => decide ((atDemand n xs).within (p.cap n))))

def oracle (p : Budget) (v : Nat) : Option (List Nat) :=
  (candidates p v).minOn? List.sum

variable {p : Budget} {v : Nat} {xs : List Nat}

theorem candidateIff : xs ∈ candidates p v ↔ Valid p v xs := by
  simp only [candidates,List.mem_filter,allSteps,List.all_eq_true,List.mem_range'_1,
    decide_eq_true_eq,Valid]
  exact and_congr_right fun _ =>
    ⟨fun all n pos room => all n ⟨pos,by omega⟩,fun all n hit => all n hit.1 (by omega)⟩

theorem attained (existsOne : ∃ xs, Valid p v xs) :
    ∃ plan, oracle p v = some plan ∧ Best p v plan := by
  obtain ⟨xs,ok⟩ := existsOne
  have member := candidateIff.mpr ok
  have present : candidates p v ≠ [] := List.ne_nil_of_mem member
  refine ⟨_,List.minOn?_eq_some_minOn present,candidateIff.mp List.minOn_mem,?_⟩
  intro ys legal
  exact List.apply_minOn_le_of_mem (f := List.sum) (candidateIff.mpr legal)

theorem correct : oracle p v = some xs ↔ Best p v xs := by
  constructor
  · intro eq
    by_cases nil : candidates p v = []
    · rw [oracle,nil] at eq
      contradiction
    obtain ⟨other,hit,best⟩ := attained ⟨_,candidateIff.mp
      (List.minOn_mem (f := List.sum) (h := nil))⟩
    cases Option.some.inj (hit.symm.trans eq)
    exact best
  · intro best
    obtain ⟨_,hit,minimal⟩ := attained ⟨_,best.1⟩
    rwa [unique best minimal]

theorem noneIff : oracle p v = none ↔ ¬∃ xs, Valid p v xs := by
  constructor
  · intro eq ok
    obtain ⟨_,hit,_⟩ := attained ok
    rw [eq] at hit
    contradiction
  · intro no
    cases result : oracle p v with
    | none => rfl
    | some ys => exact False.elim (no ⟨ys,(correct.mp result).1⟩)

end RCompress.LZ.Reservation
