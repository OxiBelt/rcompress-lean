import RCompress.Algorithms.PartitionSolver

namespace RCompress.LZ.RunEnds

/-- A byte inside its own run has a length-count witness at
    distance one. Even the last byte is legal for the relation. -/
theorem unit {a : Buffer} {i : Nat} (pos : 0 < i)
    (same : a[i]? = a[i-1]?) : Agrees a i (i-1) (count a i) := by
  intro k lt
  cases k with
  | zero => exact same
  | succ k =>
    have equality := (covers.mp (show k+1+1 ≤ count a i by omega)).2 k (Nat.lt_succ_self _)
    rw [show i+(k+1) = i+1+k by omega,show i-1+(k+1) = i+k by omega]
    exact equality.symm

end RCompress.LZ.RunEnds

namespace RCompress.LZ.Bellman

def unitSpan (g : Graph) (i : Nat) : Span := ⟨1,minimum g.limits,cap g.limits g.input i⟩

variable {g : Graph} {i n d : Nat} {p : Price}

def UnitCoverage (g : Graph) (i : Nat) :=
  ∀ n, minimum g.limits ≤ n → n ≤ cap g.limits g.input i → g.Allowed i (.copy 1 n)

theorem covered {a : Buffer} {l : Limits} {slots : Nat} (enough : 3 ≤ l.minLength)
    (window : 1 ≤ l.window)
    (aux : Secondary (Graph.indexed l a slots l.window)) (cut : aux.cutoff i ≤ RunEnds.count a i)
    (pos : 0 < i) (equal : a[i]? = a[i-1]?) :
    UnitCoverage (aux.first i) i := by
  intro n lo hi
  apply (Secondary.first_iff aux).mpr
  have high : n ≤ min (min (aux.cutoff i) l.maxLength) (a.size-i) := hi
  have low : max 1 l.minLength ≤ n := lo
  refine ⟨(Graph.full_iff enough (Nat.le_refl _)).mpr ?_,by omega⟩
  exact edge_copy.mpr ⟨⟨window,by omega,by omega,by omega⟩,by decide,pos,by omega,
    (RunEnds.unit pos equal).prefix (by omega)⟩

def unitRow (g : Graph) (price : Price) (cost : Separate g.limits price)
    (suffix : Values) (i : Nat) :=
  relax (g := g) cost suffix i (initialNode (offer price suffix i) (g.seed i)) (unitSpan g i)

theorem unit_optimal (complete : UnitCoverage g i) (live : i < g.input.size)
    (ordered : OrderedPrice g.limits p) (cost : Separate g.limits p) (suffix : Values) :
    Local g p suffix i (unitRow g p cost suffix i) := by
  let s := unitSpan g i
  have mem (n) : .copy 1 n ∈ s.tokens ↔
      minimum g.limits ≤ n ∧ n ≤ cap g.limits g.input i := by
    rw [Span.mem]
    simp [s,unitSpan,Span.contains]
  have valid (t) (h : t ∈ g.seed i :: s.tokens) : g.Allowed i t := by
    rcases List.mem_cons.mp h with rfl | more
    · exact Graph.seed_ok live
    cases t with
    | lit => exact False.elim (Span.no_literal more)
    | copy d n =>
      obtain ⟨rfl,lo,hi⟩ := Span.mem.mp more
      exact complete _ lo hi
  have compatible (n : Nat) (lo : s.lo ≤ n) (hi : n < s.lo+(s.hi+1-s.lo)) :
      g.Allowed i (.copy s.distance n) := complete _ lo (show n ≤ s.hi by omega)
  rw [unitRow,relax,scan_eq cost suffix _ _ _ _ compatible]
  obtain ⟨picked,price,best⟩ := choose_min (offer p suffix i) (g.seed i) s.tokens
  refine ⟨valid _ picked,price,?_⟩
  intro t legal
  cases t with
  | lit b =>
    have first : g.seed i = .lit b := by rw [Graph.seed,literal.mp legal.1];rfl
    exact best _ (List.mem_cons.mpr (.inl first.symm))
  | copy d n =>
    obtain ⟨range,pos,_,fit,_⟩ := edge_copy.mp legal.1
    have yes := (mem n).mpr (by unfold Range at range;unfold minimum cap;omega)
    exact Nat.le_trans (best _ (List.mem_cons_of_mem _ yes))
      (Nat.add_le_add_right (ordered 1 d n (by decide) pos range) _)

end RCompress.LZ.Bellman
