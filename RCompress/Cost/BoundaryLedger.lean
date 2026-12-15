import RCompress.Cost.ZeroStartWidth

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic

def visit (prev : Option Nat) (w : Nat) := if prev = some w then [] else [w]

def changes (prev : Option Nat) : List Nat → List Nat
  | [] => []
  | w::ws => visit prev w ++ changes (some w) ws

theorem run (prev : Option Nat) (n w : Nat) (xs : List Nat) :
    changes prev (List.replicate (n+1) w ++ xs) = visit prev w ++ changes (some w) xs := by
  induction n generalizing prev with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,changes,ih];simp [visit]

variable {p : Prices} {prev : Option Nat} {r : Run} {xs : List Nat} {rs : List Run}

theorem head (ok : Allowed p prev r) (w : Nat) (mem : w ∈ visit prev (r.value prev)) :
    w < 16 ∧ 0 < reduce p w ∧ reduce p w ≤ p r.symbol := by
  rw [visit] at mem
  split at mem
  next => contradiction
  next changed =>
    have eq := List.mem_singleton.mp mem
    by_cases low : r.symbol < 16
    · have yes : w = r.symbol := by simpa [Run.value,low] using eq
      by_cases zero : r.symbol = 0
      · rw [yes]
        refine ⟨low,?_⟩
        unfold reduce index
        rw [ite_eq_left zero]
        exact represents (Or.inl zero) ok.1
      · rw [yes]
        simp [reduce,index,low,zero,ok.1]
    · have no : r.symbol ≠ 16 := by
        intro flag
        obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp (ok.2.1.2.resolve_left (by simp [flag]))
        exact changed (by simp [Run.value,flag,h])
      have large : r.symbol = 17 ∨ r.symbol = 18 := by have := ok.2.1.1;omega
      rw [eq,Run.value,ite_eq_right low,ite_eq_right no]
      exact ⟨by decide,represents (Or.inr large) ok.1⟩

theorem head_price (ok : Allowed p prev r) :
    charge unitRate r + paid (reduce p) (visit prev (r.value prev)) ≤
      charge p r + (visit prev (r.value prev)).length := by
  cases hit : visit prev (r.value prev) with
  | nil =>
    simp only [paid,List.map_nil,List.sum_nil,charge,unitRate,List.length_nil]
    have := ok.1;omega
  | cons a as =>
    have le := (head ok a (by rw [hit];exact List.mem_cons_self)).2.2
    have no : as = [] := by
      unfold visit at hit
      split at hit
      · contradiction
      · exact (List.cons.inj hit).2.symm
    rw [no]
    simp [paid,charge,unitRate];omega

theorem budget (path : Plan p prev xs rs) :
    (∀ w ∈ changes prev xs, w < 16 ∧ 0 < reduce p w) ∧
      cost unitRate rs + paid (reduce p) (changes prev xs) ≤
        cost p rs + (changes prev xs).length := by
  induction path with
  | empty => exact ⟨by simp [changes],Nat.le_refl _⟩
  | @step prev r xs rs ok _ ih =>
    rw [show r.count = r.count-1+1 by have := r.positive;omega,run,List.forall_mem_append,
      append,List.length_append,cost_cons,cost_cons]
    refine ⟨⟨fun w mem => ⟨(head ok w mem).1,(head ok w mem).2.1⟩,ih.1⟩,?_⟩
    have := head_price ok
    omega

end RCompress.Deflate.Describe.Obligation
