import RCompress.Algorithms.CandidateGraph

namespace RCompress.LZ.Graph
open HashIndex

def seed (g : Graph) (i : Nat) := Token.lit (g.input[i]?.getD 0)

theorem seed_ok {g : Graph} {i : Nat} (inside : i < g.input.size) : g.Allowed i (g.seed i) :=
  ⟨literal.mpr (by rw [Array.getElem?_eq_getElem inside];rfl),trivial⟩

def bestOf (g : Graph) (i j : Nat) (w : Token) :=
  match g.test i j with
  | none => w
  | some s => if w.size < s.hi then .copy s.distance s.hi else w

/-- A longer witness must agree at the first byte beyond the incumbent. -/
def improve (g : Graph) (i j : Nat) (w : Token) :=
  if g.input[i+w.size]? = g.input[j+w.size]? then bestOf g i j w else w

variable {g : Graph} {i j d n depth : Nat} {w : Token} {s : Span} {candidates : List Nat}

theorem tested (ok : g.test i j = some s) :
    j < i ∧ s.distance = i-j ∧ s.lo = minimum g.limits ∧
    s.lo ≤ s.hi ∧ s.hi ≤ cap g.limits g.input i ∧
    Agrees g.input i j s.hi := by
  simp only [test] at ok
  split at ok
  next inside =>
    split at ok
    next enough =>
      cases ok
      refine ⟨inside.1,rfl,rfl,enough,?_⟩
      simp only [matchLength,Nat.sub_sub_self (Nat.le_of_lt inside.1),compare_eq]
      exact lcp_ok ..
    next => contradiction
  next => contradiction

theorem improve_eq (g : Graph) (i j : Nat) (w : Token) :
    improve g i j w = bestOf g i j w := by
  unfold improve
  split
  · rfl
  next miss =>
    rw [bestOf]
    split
    · rfl
    next found =>
      split
      next longer => exact False.elim (miss ((tested found).2.2.2.2.2 _ longer))
      next => rfl

theorem improve_bound (g : Graph) (i j : Nat) (w : Token) :
    w.size ≤ (g.improve i j w).size := by
  rw [improve_eq,bestOf]
  split
  · exact Nat.le_refl _
  split
  next growth => exact Nat.le_of_lt growth
  · exact Nat.le_refl _

theorem improve_valid (here : j ∈ g.visits i) (good : g.Allowed i w) :
    g.Allowed i (g.improve i j w) := by
  rw [improve_eq,bestOf]
  split
  · exact good
  next hit =>
    split
    · exact span_iff.mp ⟨_,List.mem_filterMap.mpr ⟨_,here,hit⟩,
        rfl,(tested hit).2.2.2.1,Nat.le_refl _⟩
    · exact good

theorem improve_covers (hit : g.test i j = some s) (w : Token) :
    s.hi ≤ (g.improve i j w).size := by
  rw [improve_eq,bestOf,hit]
  dsimp only
  split
  · exact Nat.le_refl _
  next h => exact Nat.le_of_not_gt h

def run (g : Graph) (i : Nat) (w : Token) : Nat → List Nat → Token
  | 0, _ | _, [] => w
  | k+1, j::js =>
    if cap g.limits g.input i ≤ w.size then w
    else g.run i (g.improve i j w) k js

theorem run_valid (ok : g.Allowed i w) (subset : candidates.take depth ⊆ g.visits i) :
    g.Allowed i (g.run i w depth candidates) := by
  induction depth generalizing w candidates with
  | zero => exact ok
  | succ k ih =>
    cases candidates with
    | nil => exact ok
    | cons j js =>
      rw [run]
      split
      · exact ok
      · exact ih (improve_valid (subset List.mem_cons_self) ok)
          (fun _ h => subset (List.mem_cons_of_mem _ h))

theorem maximal (g : Graph) (i : Nat) (w : Token) (depth : Nat) (js : List Nat) :
    let picked := g.run i w depth js
    w.size ≤ picked.size ∧
      ∀ j ∈ js.take depth, ∀ s, g.test i j = some s → s.hi ≤ picked.size := by
  induction depth generalizing w js with
  | zero => simp [run]
  | succ k ih =>
    cases js with
    | nil => simp [run]
    | cons j js =>
      rw [run]
      split
      next full =>
        exact ⟨Nat.le_refl _,fun _ _ _ h => Nat.le_trans (tested h).2.2.2.2.1 full⟩
      next =>
        obtain ⟨growth,cover⟩ := ih (g.improve i j w) js
        refine ⟨Nat.le_trans (improve_bound ..) growth,?_⟩
        intro x mem s hit
        rcases List.mem_cons.mp mem with rfl | tail
        · exact Nat.le_trans (improve_covers hit w) growth
        · exact cover _ tail _ hit

def pick (g : Graph) (i : Nat) := g.run i (g.seed i) g.depth (row g.index i)

theorem pick_ok (here : i < g.input.size) : g.Allowed i (g.pick i) :=
  run_valid (seed_ok here) (fun _ h => h)

theorem pick_longest {t : Token} (ok : g.Allowed i t) : t.size ≤ (g.pick i).size := by
  have best := maximal g i (g.seed i) g.depth (row g.index i)
  cases t with
  | lit => exact best.1
  | copy d n =>
    obtain ⟨s,mem,_,_,len⟩ := span_iff.mpr ok
    obtain ⟨j,inside,hit⟩ := List.mem_filterMap.mp mem
    exact Nat.le_trans len (best.2 j inside s hit)

end RCompress.LZ.Graph
