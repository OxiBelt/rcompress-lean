import RCompress.Algorithms.PriceSpans
import RCompress.Core.StableFilter

namespace RCompress.LZ.Graph

def eligible (g : Graph) (i : Nat) :=
  (g.visits i).filter fun j => decide (j < i ∧ i-j ≤ g.limits.window)

def queue (g : Graph) (f : Nat → Nat) (i : Nat) :=
  Fee.cached (fun j => f (i-j)) (g.eligible i)

/-- Do not stop on an expired distance in fee order. Only stop when
    every length has been covered. -/
def extend (g : Graph) (i floor : Nat) : List Nat → List Span
  | [] => []
  | j::js =>
    if cap g.limits g.input i ≤ floor then []
    else
      let n := g.extension i j floor
      if floor < n then ⟨i-j,floor+1,n⟩ :: extend g i n js else extend g i floor js

def deferred (g : Graph) (f : Nat → Nat) (i : Nat) :=
  g.extend i (minimum g.limits-1) (g.queue f i)

variable {g : Graph} {i j floor : Nat} {s : Span}

theorem accepted (g : Graph) (i : Nat) :
    (g.eligible i).filterMap (g.test i) = g.candidates i := by
  rw [eligible,List.filterMap_filter,candidates]
  congr 1
  funext j
  by_cases ok : j < i ∧ i-j ≤ g.limits.window <;> simp [test,ok] <;> intros <;> omega

theorem queue_eq (g : Graph) (f : Nat → Nat) (i : Nat) :
    (g.queue f i).filterMap (g.test i) = reorder f (g.candidates i) := by
  rw [queue,Fee.cached_eq,Fee.commute _ (fun s => f s.distance) _ _ ?_,accepted]
  · rfl
  intro j s hit
  rw [(tested hit).2.1]

theorem extend_eq (g : Graph) (i floor : Nat) (js : List Nat)
    (enough : minimum g.limits ≤ floor+1) :
    g.extend i floor js = Span.trim floor (js.filterMap (g.test i)) := by
  induction js generalizing floor with
  | nil => rfl
  | cons j js ih =>
    rw [extend]
    split
    next stop =>
      symm
      apply all_short
      intro s mem
      obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp mem
      exact Nat.le_trans (tested hit).2.2.2.2.1 stop
    next =>
      rw [List.filterMap_cons]
      cases hit : g.test i j with
      | none =>
        have miss : ¬ floor < g.extension i j floor := by rw [new_iff enough,hit];simp
        rw [ite_eq_right miss]
        exact ih _ enough
      | some s =>
        dsimp only
        rw [Span.trim]
        by_cases gain : floor < s.hi
        · rw [extend_hit hit gain,ite_eq_left gain,ite_eq_left gain,(tested hit).2.1,ih _ (by omega)]
        · have miss : ¬ floor < g.extension i j floor := by rw [new_iff enough,hit];simp [gain]
          rw [ite_eq_right miss,ite_eq_right gain]
          exact ih _ enough

theorem defer_eq (g : Graph) (f : Nat → Nat) (i : Nat) :
    g.deferred f i = g.ranked f i := by
  rw [deferred,extend_eq _ _ _ _ (by omega),queue_eq];rfl

end RCompress.LZ.Graph
