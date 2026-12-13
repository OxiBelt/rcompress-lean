import RCompress.Algorithms.BurstScan
import RCompress.Cost.FrozenPlans

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

def useRun (k : Nat) (rev : List Item) := !rev.isEmpty && k ≤ rev.length

def solveRun (k : Nat) (m : Config) (p : Rates) (v : Live) (rev : List Item) (later : Row) :=
  if rev.isEmpty then later
  else if useRun k rev then transform m p v rev.reverse later
  else regular m p v (original v rev) later

def solve (k : Nat) (m : Config) (p : Rates) (v : Live) (rev : List Item) : List Phrase → Row
  | [] => solveRun k m p v rev emptyRow
  | q::qs =>
    match repeated v.base.last q with
    | some a => solve k m p v (a::rev) qs
    | none =>
      let cross := after v rev
      solveRun k m p v rev (fill m p cross q (solve k m p (fast cross q) [] qs))

variable {w : Nat} {ps : List Phrase} {m : Config} {p : Rates} {k : Nat} {v : Live}
  {rev : List Item} {later : Row}

theorem run_ok (width : legal w) (valid : ∀ q ∈ original v rev, Feasible w q)
    (tail : Correct m p (after v rev) ps later) :
    Correct m p v (original v rev ++ ps) (solveRun k m p v rev later) := by
  rw [solveRun]
  split
  next empty =>
    rw [List.isEmpty_iff.mp empty] at tail ⊢
    exact tail
  rw [endState] at tail
  split
  · exact correct width (fun a mem => valid _ (List.mem_map_of_mem mem)) tail
  · exact regular_ok width valid (by rw [original,endpoint_eq];exact tail)

theorem solve_ok (k : Nat) (m : Config) (p : Rates) (width : legal w)
    (valid : ∀ q ∈ original v rev ++ ps, Feasible w q) :
    Correct m p v (original v rev ++ ps) (solve k m p v rev ps) := by
  induction ps generalizing v rev with
  | nil =>
    rw [solve]
    exact run_ok width (by simpa using valid) (seed _ _ _)
  | cons q ps ih =>
    rw [solve]
    cases eq : repeated v.base.last q with
    | some a =>
      have combine : original v (a::rev) ++ ps = original v rev ++ q::ps := by
        rw [absorbedItem rev eq,List.append_assoc,List.singleton_append]
      rw [← combine] at valid ⊢
      exact ih valid
    | none =>
      obtain ⟨ok,rem⟩ := List.forall_mem_append.mp valid
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp rem
      apply run_ok width ok
      intro i live
      simp [get,fill,i.isLt,live]
      exact step_ok width first live (ih (v := fast (after v rev) q) (rev := []) rest)

def engine (k : Nat) : Engine where
  eval m p r ps := get (solve k m p (Cache.initial r) [] ps) 7
  optimal width fits m p r := solve_ok (v := Cache.initial r) (rev := []) k m p width fits 7 rfl

end RCompress.Brotli.Encode.Optimal.Burst
