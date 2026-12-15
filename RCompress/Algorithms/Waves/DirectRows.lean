import RCompress.Algorithms.Waves.LabelExpansion

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} [DecidableEq σ]

def step (g : Tariff σ τ) (a : Graph) (w cap i : Nat) (read : Lookup σ τ) :=
  if i < a.input.size then (Row.order σ τ).prune (expand g a w cap i read)
  else [Row.empty g]

/-- A specification of the shared row recurrence without caching.
    The executable table will visit each source position only once. -/
def tree (g : Tariff σ τ) (a : Graph) (w cap : Nat) : Nat → Lookup σ τ
  | 0 => fun i => if i < a.input.size then [] else [Row.empty g]
  | fuel+1 => fun i => step g a w cap i (tree g a w cap fuel)

variable {g : Tariff σ τ} {a : Graph} {w cap i fuel : Nat} {read : Lookup σ τ}

theorem finalRow (endAt : a.input.size ≤ i) :
    (Row.order σ τ).Frontier (Viable g a w cap i) [Row.empty g] := by
  refine ⟨?_,?_,by simp⟩
  · intro x hit
    obtain rfl := List.mem_singleton.mp hit
    exact base endAt
  · intro x live
    rw [done endAt live]
    exact ⟨_,List.mem_singleton.mpr rfl,(Row.order σ τ).refl _⟩

theorem step_ok (wide : 0 < w) (ready : Ready g a w cap i read) :
    (Row.order σ τ).Frontier (Viable g a w cap i) (step g a w cap i read) := by
  rw [step]
  split
  next live =>
    exact Preference.prune_ok _ (fun _ hit => valid ready hit)
      (fun _ ok => substitution wide live ready ok)
  next stop => exact finalRow (Nat.le_of_not_gt stop)

theorem tree_ok (g : Tariff σ τ) (a : Graph) (wide : 0 < w) (cap : Nat)
    (enough : a.input.size-i ≤ fuel) :
    (Row.order σ τ).Frontier (Viable g a w cap i) (tree g a w cap fuel i) := by
  induction fuel generalizing i with
  | zero =>
    simp only [tree,ite_eq_right (by omega : ¬i < a.input.size)]
    exact finalRow (by omega)
  | succ fuel ih =>
    rw [tree]
    exact step_ok wide (fun j lt _ => ih (i := j) (by omega))

theorem solution (g : Tariff σ τ) (a : Graph) (wide : 0 < w) (cap : Nat)
    (enough : a.input.size-i ≤ fuel) :
    Answer g (a.Route i) w cap (finish g (tree g a w cap fuel i)) :=
  recover (sound a i) wide (tree_ok g a wide _ enough)

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint

def span (a : Graph) := max 1 a.limits.maxLength

theorem edgeBounds {a : Graph} {i : Nat} {t : Token} (hit : t ∈ a.edges i) :
    i < i+t.size ∧ i+t.size ≤ a.input.size ∧ t.size ≤ span a := by
  have valid := (Graph.edges_iff.mp hit).1
  have ⟨pos,le⟩ := valid.move
  exact ⟨by omega,le,by rw [← Step.size valid];exact Step.bounded valid⟩

variable {σ τ : Type} [DecidableEq σ] {a : Graph} {i : Nat} {one two : Lookup σ τ}

theorem same (g : Tariff σ τ) (w cap : Nat)
    (agree : ∀ j, i < j → j ≤ a.input.size → j-i ≤ span a → one j = two j) :
    step g a w cap i one = step g a w cap i two := by
  have eq : expand g a w cap i one = expand g a w cap i two := by
    unfold expand
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t hit
    have ⟨low,high,fit⟩ := edgeBounds hit
    rw [proposals,proposals,agree _ low high (by omega)]
  rw [step,step,eq]

def solved (g : Tariff σ τ) (a : Graph) (w cap : Nat) :=
  tree g a w cap (a.input.size+1)

theorem stable (g : Tariff σ τ) (a : Graph) (w cap i s t : Nat)
    (left : a.input.size-i ≤ s) (right : a.input.size-i ≤ t) :
    tree g a w cap s i = tree g a w cap t i := by
  induction s generalizing i t with
  | zero =>
    cases t <;> simp only [tree,step,ite_eq_right (by omega : ¬i < a.input.size)]
  | succ s ih =>
    cases t with
    | zero => simp only [tree,step,ite_eq_right (by omega : ¬i < a.input.size)]
    | succ t =>
      simp only [tree]
      exact same g _ _ (fun j _ _ _ => ih j t (by omega) (by omega))

theorem recurrence (g : Tariff σ τ) (a : Graph) (w cap i : Nat) :
    solved g a w cap i = step g a w cap i (solved g a w cap) := by
  rw [solved,tree]
  exact same g _ _ (fun j _ _ _ => stable g a w cap j a.input.size (a.input.size+1) (by omega) (by omega))

end RCompress.LZ.Wave.Joint
