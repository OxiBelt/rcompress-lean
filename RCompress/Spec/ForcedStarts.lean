import RCompress.Formats.Deflate.Quote

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic

def mark (prev : Option Nat) (w : Nat) :=
  if w = 0 ∨ prev = some w then [] else [w]

def starts (prev : Option Nat) : List Nat → List Nat
  | [] => []
  | w::ws => mark prev w ++ starts (some w) ws

theorem repeat_value (prev : Option Nat) (n w : Nat) (xs : List Nat) :
    starts prev (List.replicate (n+1) w ++ xs) = mark prev w ++ starts (some w) xs := by
  induction n generalizing prev with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,starts,ih]
    simp [mark]

variable {p : Prices} {prev : Option Nat} {r : Run} {xs : List Nat} {rs : List Run}

theorem direct (ok : Allowed p prev r) (s : Nat) (mem : s ∈ mark prev (r.value prev)) :
    s = r.symbol ∧ s < 16 ∧ 0 < p s := by
  rw [mark] at mem
  split at mem
  next => contradiction
  next condition =>
    have eq := List.mem_singleton.mp mem
    by_cases small : r.symbol < 16
    · simp only [Run.value,small,↓reduceIte] at eq
      rw [eq];exact ⟨rfl,small,ok.1⟩
    · have yes : r.symbol = 16 := by
        apply Classical.byContradiction
        intro ne
        exact condition (Or.inl (by simp [Run.value,small,ne]))
      obtain ⟨w,h⟩ := Option.ne_none_iff_exists'.mp (ok.2.1.2.resolve_left (by simp [yes]))
      exact False.elim (condition (Or.inr (by simp [Run.value,yes,h])))

theorem live (path : Plan p prev xs rs) : ∀ w ∈ starts prev xs, w < 16 ∧ 0 < p w := by
  induction path with
  | empty => simp [starts]
  | @step prev r xs rs ok _ ih =>
    rw [show r.count = r.count-1+1 by have := r.positive;omega,repeat_value,List.forall_mem_append]
    exact ⟨fun _ mem => (direct ok _ mem).2,ih⟩

end RCompress.Deflate.Describe.Obligation
