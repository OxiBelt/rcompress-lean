import RCompress.Algorithms.IntervalSolver

/-! Learned distance fees need not increase with the distance.
    Order whole match intervals by fee before trimming them. -/
namespace RCompress.LZ.Graph

def reorder (f : Nat → Nat) (ss : List Span) :=
  ss.mergeSort (fun a b => decide (f a.distance ≤ f b.distance))

def ranked (g : Graph) (f : Nat → Nat) (i : Nat) :=
  Span.trim (minimum g.limits-1) (reorder f (g.candidates i))

def SortedBy (f : Nat → Nat) (ss : List Span) :=
  ss.Pairwise (fun a b => f a.distance ≤ f b.distance)

variable {f : Nat → Nat} {ss : List Span} {g : Graph} {i n d floor : Nat} {s : Span}

theorem sortedBy (f : Nat → Nat) (ss : List Span) : SortedBy f (reorder f ss) := by
  have step : ∀ a b c : Span, decide (f a.distance ≤ f b.distance) = true →
      decide (f b.distance ≤ f c.distance) = true → decide (f a.distance ≤ f c.distance) = true :=
    fun _ _ _ x y => decide_eq_true (Nat.le_trans (of_decide_eq_true x) (of_decide_eq_true y))
  have total : ∀ a b : Span, (decide (f a.distance ≤ f b.distance) ||
      decide (f b.distance ≤ f a.distance)) = true := by simp;intros;omega
  exact List.Pairwise.imp (fun h => of_decide_eq_true h) (List.pairwise_mergeSort step total ss)

theorem reordered (f : Nat → Nat) : s ∈ reorder f ss ↔ s ∈ ss :=
  (List.mergeSort_perm ..).mem_iff

theorem cost_cover (order : SortedBy f ss) (mem : s ∈ ss) (lo : floor < n) (hi : n ≤ s.hi) :
    ∃ r ∈ Span.trim floor ss, f r.distance ≤ f s.distance ∧ r.lo ≤ n ∧ n ≤ r.hi := by
  induction ss generalizing floor with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    rw [Span.trim]
    split
    next more =>
      by_cases yes : n ≤ x.hi
      · have smaller : f x.distance ≤ f s.distance := by
          rcases List.mem_cons.mp mem with rfl | later
          · exact Nat.le_refl _
          · exact first _ later
        exact ⟨_,List.mem_cons_self,smaller,lo,yes⟩
      · have later := (List.mem_cons.mp mem).resolve_left (by intro eq;subst x;omega)
        obtain ⟨u,there,data⟩ := ih tail later (Nat.lt_of_not_ge yes)
        exact ⟨u,List.mem_cons_of_mem _ there,data⟩
    next =>
      exact ih tail ((List.mem_cons.mp mem).resolve_left (by intro eq;subst x;omega)) lo

theorem ranked_valid (hit : s ∈ g.ranked f i) (lo : s.lo ≤ n) (hi : n ≤ s.hi) :
    g.Allowed i (.copy s.distance n) := by
  have initial (t) (ok : t ∈ reorder f (g.candidates i)) :
      t.lo ≤ minimum g.limits-1+1 := by rw [(bounds ((reordered _).mp ok)).1];omega
  obtain ⟨_,_,v,old,eq,smaller,top⟩ := Span.trim_sound initial hit
  exact span_iff.mp ⟨v,(reordered _).mp old,eq,Nat.le_trans smaller lo,top.symm ▸ hi⟩

theorem ranked_cover (f : Nat → Nat) (legal : g.Allowed i (.copy d n)) :
    ∃ r ∈ g.ranked f i, f r.distance ≤ f d ∧ r.lo ≤ n ∧ n ≤ r.hi := by
  obtain ⟨v,mem,rfl,lo,hi⟩ := span_iff.mpr legal
  have := (bounds mem).1
  have pos : 0 < minimum g.limits := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  exact cost_cover (sortedBy f _) ((reordered _).mpr mem) (by omega) hi

theorem ranked_bound (g : Graph) (f : Nat → Nat) (i : Nat) :
    ((g.ranked f i).flatMap Span.tokens).length ≤ cap g.limits g.input i - (minimum g.limits-1) :=
  Span.trim_bound (fun _ mem => (bounds ((reordered _).mp mem)).2.2) _

end RCompress.LZ.Graph

namespace RCompress.LZ.Bellman
variable {g : Graph} {p : Price} {i : Nat} {s : Span}

def menu (g : Graph) (f : Nat → Nat) (i : Nat) :=
  g.seed i :: (g.ranked f i).flatMap Span.tokens

theorem ranked_fold (splitCost : Separate g.limits p) (vals : Values) (ss : List Span)
    (mem : ss ⊆ g.ranked splitCost.distanceCost i) (start : Node) :
    ss.foldl (relax (g := g) splitCost vals i) start =
      (ss.flatMap Span.tokens).foldl (takeBest (offer p vals i)) start := by
  induction ss generalizing start with
  | nil => rfl
  | cons r rs ih =>
    have ok := mem List.mem_cons_self
    have exact := scan_eq (g := g) (i := i) splitCost vals r.distance r.lo start (r.hi+1-r.lo)
      (fun n lo hi => Graph.ranked_valid ok lo (by omega))
    rw [List.foldl_cons,relax,exact,ih (fun _ m => mem (List.mem_cons_of_mem _ m)),
      List.flatMap_cons,List.foldl_append]
    rfl

theorem menu_valid {t : Token} {f : Nat → Nat} (live : i < g.input.size)
    (mem : t ∈ menu g f i) : g.Allowed i t := by
  rcases List.mem_cons.mp mem with rfl | tail
  · exact Graph.seed_ok live
  obtain ⟨u,ok,hit⟩ := List.mem_flatMap.mp tail
  cases t with
  | lit => exact False.elim (Span.no_literal hit)
  | copy =>
    obtain ⟨rfl,lo,hi⟩ := Span.mem.mp hit
    exact Graph.ranked_valid ok lo hi

theorem menu_cover (cost : Separate g.limits p) (vals : Values) {t : Token}
    (ok : g.Allowed i t) :
    ∃ u ∈ menu g cost.distanceCost i, offer p vals i u ≤ offer p vals i t := by
  cases t with
  | lit b =>
    have same : g.seed i = .lit b := by rw [Graph.seed,literal.mp ok.1];rfl
    exact ⟨_,List.mem_cons_self,by rw [same];exact Nat.le_refl _⟩
  | copy d n =>
    obtain ⟨s,mem,le,lo,hi⟩ := Graph.ranked_cover cost.distanceCost ok
    have good := edge_copy.mp (Graph.ranked_valid mem lo hi).1
    have prior := edge_copy.mp ok.1
    have price : p (.copy s.distance n) ≤ p (.copy d n) := by
      rw [← cost.agrees _ _ good.2.1 good.1,← cost.agrees _ _ prior.2.1 prior.1]
      exact Nat.add_le_add_left le _
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨s,mem,Span.mem.mpr ⟨rfl,lo,hi⟩⟩),Nat.add_le_add_right price _⟩

def ranked (g : Graph) (p : Price) (cost : Separate g.limits p) : Solver g p where
  choose vals i :=
    let v := initialNode (offer p vals i) (g.seed i)
    (g.ranked cost.distanceCost i).foldl (relax (g := g) cost vals i) v
  optimal := by
    intro vals i live
    rw [ranked_fold cost vals _ (fun _ m => m)]
    obtain ⟨mem,eq,lower⟩ :=
      choose_min (offer p vals i) (g.seed i) ((g.ranked cost.distanceCost i).flatMap Span.tokens)
    refine ⟨menu_valid live mem,eq,?_⟩
    intro t legal
    obtain ⟨w,member,le⟩ := menu_cover cost vals legal
    exact Nat.le_trans (lower w member) le

end RCompress.LZ.Bellman
