import RCompress.Spec.ForcedStarts

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic

def unitRate : Prices := fun _ => 1
def paid (p : Prices) (ws : List Nat) := (ws.map p).sum

theorem append (p : Prices) (xs ys : List Nat) :
    paid p (xs++ys) = paid p xs + paid p ys := by simp [paid]

variable {p : Prices} {prev : Option Nat} {r : Run} {xs : List Nat} {rs : List Run}

theorem one (ok : Allowed p prev r) :
    charge unitRate r + paid p (mark prev (r.value prev)) ≤
      charge p r + (mark prev (r.value prev)).length := by
  cases hit : mark prev (r.value prev) with
  | nil =>
    simp only [paid,List.map_nil,List.sum_nil,charge,unitRate,List.length_nil]
    have := ok.1;omega
  | cons a as =>
    have eq := (direct ok a (by rw [hit];exact List.mem_cons_self)).1
    have no : as = [] := by
      unfold mark at hit
      split at hit
      · contradiction
      · exact (List.cons.inj hit).2.symm
    rw [eq,no]
    simp [paid,charge,unitRate];omega

theorem charged (path : Plan p prev xs rs) :
    Plan unitRate prev xs rs ∧
    cost unitRate rs + paid p (starts prev xs) ≤ cost p rs + (starts prev xs).length := by
  induction path with
  | empty => exact ⟨.empty _,Nat.le_refl _⟩
  | @step prev r xs rs ok _ ih =>
    refine ⟨.step ⟨Nat.zero_lt_succ _,ok.2⟩ ih.1,?_⟩
    rw [show r.count = r.count-1+1 by have := r.positive;omega,repeat_value,
      append,List.length_append,cost_cons,cost_cons]
    have := one ok
    omega

def relaxed (xs : List Nat) := ((solve unitRate xs).map Quote.price).getD 0

theorem row (path : Plan p none xs rs) :
    relaxed xs + paid p (starts none xs) ≤ cost p rs + (starts none xs).length := by
  obtain ⟨trial,charge⟩ := charged path
  obtain ⟨q,hit,le⟩ := (optimal _ _).cover _ trial
  rw [relaxed,hit,Option.map_some,Option.getD_some]
  omega

end RCompress.Deflate.Describe.Obligation
