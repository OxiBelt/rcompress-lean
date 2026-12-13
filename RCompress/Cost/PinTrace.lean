import RCompress.Cost.PhaseCache

namespace RCompress.PhaseCache

/-- Once a selected phase is first seen it stays. -/
def pin (k : Nat) : Trace := fun i => List.range (min i k)

variable {p k n : Nat}

theorem legalPin (cap : k ≤ p) : Legal p k (pin k) := by
  constructor
  · simp [pin]
  · intro i;simp [pin];omega
  · intro i j mem
    simp only [pin,List.mem_range,List.mem_cons] at mem ⊢
    by_cases eq : j = i
    · left;rw [eq,Nat.mod_eq_of_lt (by omega : i < p)]
    · right;omega

theorem tight (cap : k ≤ p) (short : n ≤ p) (t : Nat) :
    hits (pin k) p (p*(t+1)) n = min k n := by
  apply Nat.le_antisymm ((legalPin cap).limit short _)
  have sub : List.range (min k n) ⊆ served (pin k) p (p*(t+1)) n := by
    intro i mem
    rw [List.mem_range] at mem
    simp only [served,List.mem_filter,List.mem_range,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega : i < p),decide_eq_true_eq,pin]
    rw [Nat.mul_succ]
    omega
  simpa only [hits,List.length_range] using List.nodup_range.length_le_of_subset sub

end RCompress.PhaseCache
