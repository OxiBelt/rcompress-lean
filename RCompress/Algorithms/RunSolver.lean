import RCompress.Algorithms.UnitDistance

namespace RCompress.LZ.Bellman

variable {p : Price} {i : Nat} {a : Buffer} {slots : Nat} {limits : Limits}
  {suffix : Values} {x y : Node}

theorem included {g s : Graph} (h : Local s p suffix i x)
    (eq : ∀ t, g.Allowed i t ↔ s.Allowed i t) : Local g p suffix i x :=
  ⟨(eq _).mpr h.legal,h.exact,fun t ok => h.lower t ((eq _).mp ok)⟩

abbrev fullGraph (limits : Limits) (a : Buffer) (slots : Nat) :=
  Graph.indexed limits a slots limits.window

theorem low_only (aux : Secondary (fullGraph limits a slots))
    (bounded : cap limits a i ≤ aux.cutoff i)
    (h : Local (aux.first i) p suffix i x) :
    Local (fullGraph limits a slots) p suffix i x := by
  apply included h
  intro t
  cases t with
  | lit => simp [Graph.Allowed,literal,Secondary.first]
  | copy d n =>
    rw [Secondary.first_iff]
    refine ⟨fun ok => ⟨ok,?_⟩,And.left⟩
    have edge : Edge limits a i (.copy d n) := ok.1
    obtain ⟨range,_,_,fit,_⟩ := edge_copy.mp edge
    have hi := range.2.2.2
    unfold cap at bounded;omega

theorem high_only (aux : Secondary (fullGraph limits a slots))
    (long : 3 ≤ limits.minLength) (short : aux.cutoff i < minimum limits)
    (h : Local (aux.second i) p suffix i x) :
    Local (fullGraph limits a slots) p suffix i x := by
  apply included h
  intro t
  cases t with
  | lit => simp [Graph.Allowed,literal,Secondary.second]
  | copy d n =>
    rw [Secondary.full_second aux long]
    refine ⟨fun ok => ⟨ok,?_⟩,And.left⟩
    have edge : Edge limits a i (.copy d n) := ok.1
    exact Nat.lt_of_lt_of_le short (edge_interval.mp edge).2.2.2.1

def quick (a : Buffer) (i : Nat) := decide (0 < i ∧ a[i]? = a[i-1]?)

def leftRow {g : Graph} (aux : Secondary g) (sorted : g.Ordered)
    (ordered : OrderedPrice g.limits p) (cost : Separate g.limits p) (vals : Values) (i : Nat) :=
  if quick g.input i then
    unitRow (aux.first i) p (cost.restrict (aux.first_subset i)) vals i
  else (part aux sorted ordered cost i).choose vals i

theorem left_optimal (aux : Secondary (fullGraph limits a slots))
    (long : 3 ≤ limits.minLength) (win : 1 ≤ limits.window)
    (ordered : OrderedPrice limits p) (cost : Separate limits p)
    (small : aux.cutoff i ≤ RunEnds.count a i) (vals : Values) (live : i < a.size) :
    Local (aux.first i) p vals i (leftRow aux (Graph.order _ _ _ _) ordered cost vals i) := by
  unfold leftRow
  split
  next hit =>
    obtain ⟨pos,agree⟩ := of_decide_eq_true hit
    exact unit_optimal (covered long win aux small pos agree) live
      (fun _ _ _ positive le r => ordered _ _ _ positive le (aux.first_subset i r)) _ _
  next => exact (part aux (Graph.order _ _ _ _) ordered cost i).optimal vals i live

def combined {g : Graph} (complete : g = fullGraph limits a slots)
    (aux : Secondary g) (sorted : g.Ordered) (long : 3 ≤ g.limits.minLength)
    (win : 1 ≤ g.limits.window) (ordered : OrderedPrice g.limits p) (cost : Separate g.limits p)
    (bounded : ∀ i, aux.cutoff i ≤ RunEnds.count g.input i) : Solver g p where
  choose vals i :=
    if aux.cutoff i < minimum g.limits then (remainder aux ordered cost i).choose vals i
    else if cap g.limits g.input i ≤ aux.cutoff i then leftRow aux sorted ordered cost vals i
    else cheaper (leftRow aux sorted ordered cost vals i) ((remainder aux ordered cost i).choose vals i)
  optimal := by
    subst g
    intro vals i live
    have first := left_optimal aux long win ordered cost (bounded i) vals live
    have second := (remainder aux ordered cost i).optimal vals i live
    split
    next short => exact high_only aux long short second
    next =>
      split
      next covered => exact low_only aux covered first
      next => exact combine (aux.split_iff long i) first second

def runSolver (g : Graph) (complete : g = fullGraph limits a slots)
    (long : 3 ≤ g.limits.minLength) (win : 1 ≤ g.limits.window)
    (ordered : OrderedPrice g.limits p) (cost : Separate g.limits p) : Solver g p :=
  let aux := RunEnds.secondary g slots long
  combined complete aux (by subst g;exact Graph.order _ _ _ _) long win ordered cost (fun i =>
    Nat.le_of_eq ((RunEnds.table_exact g.input).2 i (Nat.zero_le _)))

end RCompress.LZ.Bellman
