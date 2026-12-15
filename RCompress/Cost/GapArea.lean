import RCompress.Algorithms.ResponseSum

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

def space (bs : List Batch) :=
  Finite.All.weight (group bs 0) + (group bs 0).length

theorem gaps (xs : List Nat) :
    space (batches xs) ≤ xs.length + Finite.startCharge xs := by
  cases xs with
  | nil => simp [space,Finite.All.weight,batches,group]
  | cons w ws =>
    have rest := gaps (ws.drop (span w ws))
    have len := congrArg List.length (Describe.after w ws).1
    rw [List.length_append,List.length_replicate] at len
    rw [space,batches]
    by_cases zero : w = 0
    · have stop : (ws.drop (span w ws)).head? ≠ some 0 := zero ▸ (Describe.after w ws).2
      rw [Finite.startCharge,ite_eq_right stop] at rest
      subst w
      simp only [space,Finite.All.weight,group] at rest
      simp [Finite.startCharge,Finite.All.weight,group,Batch.size] at *
      omega
    · simp [Finite.startCharge,group,zero]
      simp only [space,Finite.startCharge,group] at rest
      split at rest <;> omega
termination_by xs.length
decreasing_by subst_vars;simp;omega

theorem range {b : Dynamic.Books} (ok : Dynamic.CountsOK b) :
    space (batches (input b)) ≤ 319 ∧
      Finite.All.weight (group (batches (input b)) 0) ≤ 318 := by
  have le := gaps (input b)
  have total := total_widths ok
  refine ⟨by unfold Finite.startCharge at le;split at le <;> omega,?_⟩
  have sum := Finite.All.split_cost (batches (input b))
  rw [Finite.All.weight,Finite.All.weight,Finite.All.weight,batch_size] at sum
  unfold Finite.All.weight
  omega

end RCompress.Deflate.Describe.Number.Cache
