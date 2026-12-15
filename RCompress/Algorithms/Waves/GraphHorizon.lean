import RCompress.Algorithms.Waves.SuffixRing

namespace RCompress.LZ.Wave.Joint.Ring

def peak {α : Type} (score : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => max (score x) (peak score xs)

theorem peak_iff {α : Type} {f : α → Nat} {xs : List α} {k : Nat} :
    peak f xs ≤ k ↔ ∀ x ∈ xs, f x ≤ k := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => rw [peak,Nat.max_le,List.forall_mem_cons,ih]

def horizon (a : Graph) (start : Nat) :=
  peak (fun i => max 1 (peak Span.hi (a.candidates i))) (List.range' start (a.input.size-start))

variable {a : Graph} {i start k : Nat}

theorem active {s : Span} (hit : s ∈ a.candidates i) : s.lo ≤ s.hi := by
  obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp hit
  rw [Graph.test] at eq
  split at eq
  next =>
    dsimp only at eq
    split at eq
    next low => cases eq;exact low
    next => contradiction
  next => contradiction

theorem spot (live : i < a.input.size) :
    max 1 (peak Span.hi (a.candidates i)) ≤ k ↔ ∀ t ∈ a.edges i, t.size ≤ k := by
  rw [Nat.max_le,peak_iff]
  constructor
  · rintro ⟨literal,all⟩ t hit
    cases t with
    | lit => exact literal
    | copy d n =>
      obtain ⟨s,mem,_,_,hi⟩ := Graph.span_iff.mpr (Graph.edges_iff.mp hit)
      exact Nat.le_trans hi (all s mem)
  · intro all
    have lit : a.Allowed i (.lit a.input[i]) :=
      ⟨literal.mpr (Array.getElem?_eq_getElem live),True.intro⟩
    refine ⟨all _ (Graph.edges_iff.mpr lit),?_⟩
    intro s yes
    have matchEdge : a.Allowed i (.copy s.distance s.hi) :=
      Graph.span_iff.mp ⟨s,yes,rfl,active yes,Nat.le_refl _⟩
    exact all _ (Graph.edges_iff.mpr matchEdge)

theorem sharp : horizon a start ≤ k ↔ Enough a start k := by
  rw [horizon,peak_iff]
  constructor
  · intro all i le t hit
    have ⟨greater,top,_⟩ := edgeBounds hit
    exact (spot (by omega : i < a.input.size)).mp
      (all i (List.mem_range'_1.mpr ⟨le,by omega⟩)) t hit
  · intro enough i hit
    obtain ⟨le,lt⟩ := List.mem_range'_1.mp hit
    exact (spot (by omega : i < a.input.size)).mpr (enough i le)

theorem limited (a : Graph) (start : Nat) :
    horizon a start ≤ min (span a) (a.input.size-start) :=
  sharp.mpr (defaultSlots a start)

theorem reduced {σ τ : Type} [DecidableEq σ] (g : Tariff σ τ) (a : Graph) (w cap start : Nat) :
    search g a w cap start (horizon a start) = Joint.search g a w cap start :=
  preserved (sharp.mp (Nat.le_refl _))

end RCompress.LZ.Wave.Joint.Ring
