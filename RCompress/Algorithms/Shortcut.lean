import RCompress.Algorithms.Deferred

namespace RCompress.LZ.Graph

/-- Certification may be conservative. Declining it only triggers
    stable fee sorting of the remaining row. -/
def SuffixCheap (window : Nat) (f : Nat → Nat) (good : Nat → Bool) :=
  ∀ d e, good d = true → 0 < d → d ≤ e → e ≤ window → f d ≤ f e

def fallback (g : Graph) (f : Nat → Nat) (i floor : Nat) (js : List Nat) :=
  let candidates := js.filter fun j => decide (j < i ∧ i-j ≤ g.limits.window)
  g.extend i floor (Fee.cached (fun j => f (i-j)) candidates)

def stream (g : Graph) (f : Nat → Nat) (good : Nat → Bool) (i floor : Nat) :
    Nat → List Nat → List Span
  | 0,_ | _,[] => []
  | k+1,j::js =>
    if cap g.limits g.input i ≤ floor ∨ g.limits.window < i-j then []
    else if j < i ∧ good (i-j) then
      let n := g.extension i j floor
      if floor < n then ⟨i-j,floor+1,n⟩ :: stream g f good i n k js
      else stream g f good i floor k js
    else fallback g f i floor ((j::js).take (k+1))

def guided (g : Graph) (f : Nat → Nat) (good : Nat → Bool) (i : Nat) :=
  stream g f good i (minimum g.limits-1) g.depth (HashIndex.row g.index i)

variable {g : Graph} {f : Nat → Nat} {good : Nat → Bool} {i j k floor : Nat} {s : Span}

theorem fallback_eq (g : Graph) (f : Nat → Nat) (i floor : Nat) (js : List Nat)
    (enough : minimum g.limits ≤ floor+1) :
    fallback g f i floor js = Span.trim floor (reorder f (js.filterMap (g.test i))) := by
  have eq : (js.filter (fun j => decide (j < i ∧ i-j ≤ g.limits.window))).filterMap (g.test i) =
      js.filterMap (g.test i) := by
    rw [List.filterMap_filter];congr 1;funext j
    by_cases ok : j < i ∧ i-j ≤ g.limits.window <;> simp [test,ok] <;> intros <;> omega
  rw [fallback,extend_eq _ _ _ _ enough,Fee.cached_eq,
    Fee.commute _ (fun s => f s.distance) _ _ ?_,eq]
  · rfl
  intro j s hit;rw [(tested hit).2.1]

theorem tested_range (hit : g.test i j = some s) : i-j ≤ g.limits.window := by
  rw [test] at hit
  split at hit
  next ok => exact ok.2
  next => contradiction

theorem forced (cert : SuffixCheap g.limits.window f good) (hit : g.test i j = some s)
    (yes : good (i-j) = true) {js : List Nat} (sorted : ∀ y ∈ js, j > y) :
    reorder f (s :: js.filterMap (g.test i)) = s :: reorder f (js.filterMap (g.test i)) := by
  refine Fee.splice (p := fun s : Span => f s.distance) (u := []) (v := reorder f _)
    rfl (by simp) ?_
  intro b mem
  obtain ⟨y,inside,hit'⟩ := List.mem_filterMap.mp ((reordered f).mp mem)
  rw [(tested hit).2.1,(tested hit').2.1]
  have := (tested hit).1
  have := sorted _ inside
  exact cert _ _ yes (by omega) (by omega) (tested_range hit')

theorem stream_eq (cert : SuffixCheap g.limits.window f good) (i floor k : Nat) (js : List Nat)
    (sorted : js.Pairwise (· > ·)) (enough : minimum g.limits ≤ floor+1) :
    stream g f good i floor k js =
      Span.trim floor (reorder f ((js.take k).filterMap (g.test i))) := by
  induction k generalizing floor js with
  | zero => simp [stream,reorder,Span.trim]
  | succ k ih =>
    cases js with
    | nil => simp [stream,reorder,Span.trim]
    | cons j js =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      rw [stream]
      split
      next stop =>
        symm
        apply all_short
        intro s mem
        obtain ⟨y,inside,hit⟩ := List.mem_filterMap.mp ((reordered f).mp mem)
        have := (tested hit).2.2.2.2.1
        have := tested_range hit
        have lower : y ≤ j := by
          rcases List.mem_cons.mp (List.take_subset _ _ inside) with rfl | m
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (first y m)
        omega
      next =>
        split
        next pass =>
          rw [List.take_succ_cons,List.filterMap_cons]
          cases hit : g.test i j with
          | none =>
            have miss : ¬ floor < g.extension i j floor := by rw [new_iff enough,hit];simp
            rw [ite_eq_right miss]
            exact ih _ _ tail enough
          | some s =>
            dsimp only
            rw [forced cert hit pass.2 (fun y m => first y (List.take_subset _ _ m)),Span.trim]
            by_cases gain : floor < s.hi
            · rw [extend_hit hit gain,ite_eq_left gain,ite_eq_left gain,(tested hit).2.1,ih _ _ tail (by omega)]
            · have miss : ¬ floor < g.extension i j floor := by rw [new_iff enough,hit];simp [gain]
              rw [ite_eq_right miss,ite_eq_right gain]
              exact ih _ _ tail enough
        next => exact fallback_eq _ _ _ _ _ enough

theorem guided_eq (cert : SuffixCheap g.limits.window f good) (order : g.Ordered) (i : Nat) :
    g.guided f good i = g.ranked f i := stream_eq cert i _ _ _ (order i) (by omega)

end RCompress.LZ.Graph
