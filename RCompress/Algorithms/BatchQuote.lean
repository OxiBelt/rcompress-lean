import RCompress.Cost.QuoteArithmetic
import RCompress.Spec.HeaderCost
import RCompress.Algorithms.HeaderAll

namespace RCompress.Deflate.Describe.Finite
open RCompress.Deflate.Dynamic

def send (p : Prices) : List Batch → Option Quote
  | [] => some zero
  | b::bs => glue (Number.quote p b.value false b.size) (send p bs)

def plan (p : Prices) (xs : List Nat) := send p (batches xs)

variable {p : Prices} {xs : List Nat}

theorem optimal (cheap : p 18 ≤ 7) (xs : List Nat) (low : ∀ w ∈ xs, w < 16) :
    Best p none xs (plan p xs) := by
  cases xs with
  | nil => rw [plan,batches,send];exact empty_best
  | cons w ws =>
    obtain ⟨small,tail⟩ := List.forall_mem_cons.mp low
    have closed : ∀ x, (ws.drop (span w ws)).head? = some x → some w ≠ some x := by
      intro x eq hit
      exact (after w ws).2 (eq.trans hit.symm)
    have rest := optimal cheap (ws.drop (span w ws))
      (fun v mem => tail v (List.mem_of_mem_drop mem))
    have next := different (fun _ _ => by simp) closed rest
    have result := paste (after w ws).2 (Nat.zero_lt_succ (span w ws))
      (Number.exact_quote small cheap false (span w ws+1)) next
    rw [List.replicate_succ,List.cons_append,← (after w ws).1] at result
    rw [plan,batches,send]
    exact result
termination_by xs.length
decreasing_by subst_vars;simp;omega

theorem small (b : Books) : ∀ w ∈ b.literals++b.distances, w < 16 :=
  fun w mem => Nat.lt_succ_of_le ((List.mem_append.mp mem).elim (b.left.2 w) (b.right.2 w))

end RCompress.Deflate.Describe.Finite
