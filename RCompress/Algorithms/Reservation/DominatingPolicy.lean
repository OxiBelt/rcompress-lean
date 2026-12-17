import RCompress.Algorithms.Reservation.RetrievePolicy

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

variable {p : Budget} {s : Shape} {v : Nat} {xs : List Nat}

theorem covered (ok : Applies p s) (valid : Valid p v xs) :
    ∃ q ∈ points s v, q.writes ≤ xs.sum ∧ q.excess ≤ loss p v xs := by
  have own : Within p v xs (loss p v xs) := (lossIff valid).mp (Nat.le_refl _)
  have yes : ∃ ys, Cheapest p v (loss p v xs) ys := by
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact ⟨_,zero p _⟩
    · exact ⟨_,cheaper ok ((feasibleCut s live).mpr (lower ok valid))⟩
  obtain ⟨ys,chosen⟩ := yes
  refine ⟨observe p v ys,(described ok).mpr ⟨ys,efficient chosen,rfl⟩,?_,?_⟩
  · exact chosen.2.2 xs valid own
  · exact (lossIff chosen.1).mpr chosen.2.1

def eligible (s : Shape) (v budget : Nat) :=
  (points s v).filter (fun q => decide (q.writes ≤ budget))

theorem present (ok : Applies p s) (v budget : Nat) :
    eligible s v budget ≠ [] ↔ ∃ xs, Valid p v xs ∧ xs.sum ≤ budget := by
  constructor
  · intro h
    obtain ⟨q,mem⟩ := List.exists_mem_of_ne_nil _ h
    simp only [eligible,List.mem_filter,decide_eq_true_eq] at mem
    obtain ⟨eff,price,_⟩ := read ok mem.1
    exact ⟨_,eff.1,Nat.le_trans (Nat.le_of_eq price) mem.2⟩
  · rintro ⟨xs,valid,limit⟩
    obtain ⟨q,mem,price,_⟩ := covered ok valid
    exact List.ne_nil_of_mem (show q ∈ eligible s v budget by
      simp only [eligible,List.mem_filter,decide_eq_true_eq]
      exact ⟨mem,Nat.le_trans price limit⟩)

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
