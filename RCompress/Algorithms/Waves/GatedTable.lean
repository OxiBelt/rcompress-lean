import RCompress.Algorithms.Waves.PriceGate
import RCompress.Algorithms.Waves.DownwardComparisons
import RCompress.Algorithms.Waves.DirectTable

namespace RCompress.LZ.Wave.Joint.Gate
variable {σ τ : Type} [DecidableEq σ]
  {g : Tariff σ τ} {allow : Token → Bool} {a : Graph} {w cap i start z : Nat}

def Certified (g : Tariff σ τ) (allow : Token → Bool) (a : Graph) (w cap start z : Nat) :=
  ∀ i, start ≤ i → ∀ x, Viable g a w cap i x → test allow x = belowLimit z x

theorem local_eq (ok : Certified g allow a w cap start z)
    (pos : start ≤ i) (read : Lookup σ τ) (ready : Ready g a w cap i read) :
    step (g.restrict allow) a w cap i (thin allow read) =
      (step g a w cap i read).filter (test allow) := by
  rw [step,step]
  split
  next live =>
    have eq := List.filter_congr (l := expand g a w cap i read)
      (fun x hit => ok i pos x (valid ready hit))
    have pruned := List.filter_congr
      (l := (Row.order σ τ).prune (expand g a w cap i read))
      (fun x hit => ok i pos x (valid ready (((Row.order σ τ).basic _).valid x hit)))
    rw [expand_eq,eq,pruned,Preference.Down.prune (below_closed z σ τ)]
  next => rfl

theorem rows (ok : Certified g allow a w cap start z) (wide : 0 < w)
    (pos : start ≤ i) (n : Nat) (filled : a.input.size-i ≤ n) :
    tree (g.restrict allow) a w cap n i = (tree g a w cap n i).filter (test allow) := by
  induction n generalizing i with
  | zero =>
    simp only [tree,ite_eq_right (show ¬i < a.input.size by omega)]
    rfl
  | succ n ih =>
    rw [tree,tree]
    have reach : Ready g a w cap i (tree g a w cap n) :=
      fun j lt _ => tree_ok _ _ wide _ (by omega)
    exact (Joint.same _ _ _ (fun j lo hi _ => ih (i := j) (by omega) (by omega))).trans
      (local_eq ok pos _ reach)

theorem initial (ok : Certified g allow a w cap start z) (wide : 0 < w) (pos : start ≤ i) :
    Joint.initial (g.restrict allow) a w cap i =
      (Joint.initial g a w cap i).filter (test allow) := by
  rw [initial_eq,initial_eq]
  exact rows ok wide pos _ (by omega)

theorem work (ok : Certified g allow a w cap start z) (wide : 0 < w) (pos : start ≤ i) :
    let original := expand g a w cap i (solved g a w cap)
    let filtered := expand (g.restrict allow) a w cap i (solved (g.restrict allow) a w cap)
    filtered.length ≤ original.length ∧
      (Row.order σ τ).cost filtered ≤ (Row.order σ τ).cost original := by
  have ready : Ready g a w cap i (solved g a w cap) :=
    fun j _ _ => tree_ok _ _ wide _ (by omega)
  have eq : expand (g.restrict allow) a w cap i (solved (g.restrict allow) a w cap) =
      expand (g.restrict allow) a w cap i (thin allow (solved g a w cap)) := by
    rw [expand,expand,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t hit
    have bound := edgeBounds hit
    have same : solved (g.restrict allow) a w cap (i+t.size) =
        thin allow (solved g a w cap) (i+t.size) :=
      rows ok wide (by omega) _ (by omega)
    rw [proposals,proposals,same]
  have right := List.filter_congr (l := expand g a w cap i (solved g a w cap))
    (fun x h => ok i pos x (valid ready h))
  dsimp only
  rw [eq,expand_eq,right]
  exact ⟨List.length_filter_le ..,Preference.Down.cost (below_closed z σ τ) _⟩

end RCompress.LZ.Wave.Joint.Gate
