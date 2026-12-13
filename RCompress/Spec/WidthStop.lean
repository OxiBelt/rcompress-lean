import RCompress.Spec.ProgramInverse

namespace RCompress.Brotli.Run.Aux
open Wire

variable {ws : List Nat} {xs rest : Bits} {c : Code} {r : Repetition} {space n : Nat}

theorem lengths_stop (got : (lengths c r space n).run xs = some (ws,rest)) :
    mass 15 ws = space ∧ Closed ws := by
  induction n generalizing r space xs ws with
  | zero =>
    rw [lengths] at got
    split at got
    next empty => cases got;exact ⟨empty.symm,by simp [Closed]⟩
    next => contradiction
  | succ n ih =>
    rw [lengths] at got
    split at got
    next empty => cases got;exact ⟨empty.symm,by simp [Closed]⟩
    next openSpace =>
      rw [Grammar.run_bind] at got
      obtain ⟨⟨e,data⟩,_,more⟩ := Option.bind_eq_some_iff.mp got
      dsimp only at more
      split at more
      next fit =>
        rw [Grammar.run_bind] at more
        obtain ⟨⟨ys,left⟩,read,step⟩ := Option.bind_eq_some_iff.mp more
        dsimp only at step
        split at step
        · cases step
          obtain ⟨sum,last⟩ := ih read
          have size : mass 15 (List.replicate e.count e.width ++ ys) = space := by
            rw [mass_replicate,sum];omega
          refine ⟨size,?_⟩
          by_cases tail : ys = []
          · subst ys
            have nz : e.width ≠ 0 := by
              intro zero
              simp [zero,cost,mass] at size
              omega
            simpa [Closed,List.getLast?_replicate,Nat.ne_of_gt fit.2.1] using nz
          · rw [Closed,List.getLast?_append,List.getLast?_eq_some_getLast tail]
            rw [Closed,List.getLast?_eq_some_getLast tail] at last
            exact last
        · contradiction
      next => contradiction

end RCompress.Brotli.Run.Aux
