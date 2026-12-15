import RCompress.Spec.HeaderObligations

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic

variable {p : Prices} {prev : Option Nat} {r : Run} {xs : List Nat} {rs : List Run}

def Paid (p : Prices) (xs : List Nat) (rs : List Run) :=
  (∀ w ∈ xs, w < 16 ∧ 0 < reduce p w) ∧
    cost unitRate rs + paid (reduce p) xs ≤ cost p rs + xs.length

theorem empty (p : Prices) : Paid p [] [] := ⟨by simp,Nat.le_refl _⟩

theorem Paid.join {ys : List Nat} {ss : List Run}
    (first : Paid p xs rs) (rest : Paid p ys ss) : Paid p (xs++ys) (rs++ss) := by
  refine ⟨List.forall_mem_append.mpr ⟨first.1,rest.1⟩,?_⟩
  have := first.2
  have := rest.2
  rw [cost_append,cost_append,append,List.length_append]
  omega

theorem atom (ok : Allowed p prev r) (short : r.symbol < 16) :
    Paid p [r.symbol] [r] := by
  have lower : 0 < reduce p r.symbol ∧ reduce p r.symbol ≤ p r.symbol := by
    by_cases zero : r.symbol = 0
    · rw [reduce,index,ite_eq_left zero];exact represents (Or.inl zero) ok.1
    · simp [reduce,index,zero,ok.1]
  refine ⟨by simpa using And.intro short lower.1,?_⟩
  simp only [cost,paid,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_singleton,charge,unitRate]
  omega

theorem tiny (path : Plan p prev xs rs) (le : xs.length ≤ 2) : Paid p xs rs := by
  induction path with
  | empty => exact empty _
  | @step prev r xs rs ok _ ih =>
    rw [List.length_append,List.length_replicate] at le
    have forced : r.symbol < 16 := by
      by_cases h : r.symbol < 16
      · exact h
      · rw [Run.count,ite_eq_right h] at le
        split at le <;> omega
    rw [Run.count,ite_eq_left forced,Run.value,ite_eq_left forced]
    exact (atom ok forced).join (ih (by omega))

theorem three {w : Nat} (path : Plan p none (List.replicate 3 w) rs) (pos : w ≠ 0) :
    Paid p (List.replicate 3 w) rs := by
  rw [List.replicate_succ] at path ⊢
  obtain ⟨r,tail,more,rfl,ok,value,eq,later⟩ := path.start
  have forced : r.symbol < 16 := by
    by_cases h : r.symbol < 16
    · exact h
    · simp [Run.value,h] at value
      omega
  rw [Run.count,ite_eq_left forced] at eq
  have same : r.symbol = w := by simpa [Run.value,forced] using value
  have rest : List.replicate 2 w = tail := eq
  rw [rest]
  have singleton : Paid p [w] [r] := same ▸ atom ok forced
  exact singleton.join (tiny later (Nat.le_of_eq ((congrArg List.length rest.symm).trans List.length_replicate)))

end RCompress.Deflate.Describe.Obligation
