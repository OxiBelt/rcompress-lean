import RCompress.Algorithms.FareMarks
import RCompress.Formats.Deflate.DynamicPass

namespace RCompress.LZ.Bellman
variable {g : Graph} {p : Price}

def withRows (g : Graph) (p : Price) (cost : Separate g.limits p)
    (rows : Nat → List Span) (same : rows = g.ranked cost.distanceCost) : Solver g p where
  choose vals i :=
    let v := initialNode (offer p vals i) (g.seed i)
    (rows i).foldl (relax (g := g) cost vals i) v
  optimal := by
    subst rows
    exact (ranked g p cost).optimal

theorem withRows_eq (cost : Separate g.limits p) (rows : Nat → List Span)
    (same : rows = g.ranked cost.distanceCost) :
    withRows g p cost rows same = ranked g p cost := by subst rows;rfl

end RCompress.LZ.Bellman

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic

inductive Method
  | eager | deferred | guided
  deriving Repr, DecidableEq

variable {h xs : Bytes} {t : Task h xs}

def Method.prepare (m : Method) (ds : Array Nat) (z : Nat) :=
  match m with
  | .guided => flags ds z
  | _ => #[]

def Method.rows (m : Method) (g : Graph) (ds : Array Nat) (z : Nat) (marks : Array Bool) :=
  let f := fromDistance ds z
  match m with
  | .eager => g.ranked f
  | .deferred => g.deferred f
  | .guided => g.guided f (readyAt marks)

theorem Method.rows_eq (m : Method) (t : Task h xs) (ordered : t.graph.Ordered)
    (ds : Array Nat) (z : Nat) :
    m.rows t.graph ds z (m.prepare ds z) = t.graph.ranked (fromDistance ds z) := by
  cases m with
  | eager => rfl
  | deferred => exact funext (Graph.defer_eq _ _)
  | guided =>
    have ok : Graph.SuffixCheap t.graph.limits.window (fromDistance ds z) (readyAt (flags ds z)) := by
      rw [t.profile];exact certified ds z
    exact funext (Graph.guided_eq ok ordered)

@[noinline] def onTables (g : Graph) (ls ds : Array Nat) (z : Nat)
    (cost : Bellman.Separate g.limits (price ls ds z)) (rows : Nat → List Span)
    (ok : rows = g.ranked cost.distanceCost) :=
  Bellman.withRows g (price ls ds z) cost rows ok

def Method.solver (m : Method) (t : Task h xs) (ordered : t.graph.Ordered)
    (b : Books) (z : Nat) :=
  onTables t.graph b.literals.toArray b.distances.toArray z (t.profile.symm ▸ separate b z)
    (m.rows t.graph b.distances.toArray z (m.prepare b.distances.toArray z)) (by
      rw [m.rows_eq t ordered]
      cases t with
      | mk g same _ =>
        dsimp only at same ⊢
        cases g with
        | mk l input index depth =>
          dsimp only at same ⊢
          subst l;rfl)

def Method.path (m : Method) (t : Task h xs) (ordered : t.graph.Ordered) (b : Books) (z : Nat) :=
  Bellman.parse (m.solver t ordered b z) h.length

theorem Method.path_eq (m : Method) (t : Task h xs) (ordered : t.graph.Ordered) :
    m.path t ordered = t.path := by
  funext b z
  rw [path,solver,onTables,Bellman.withRows_eq];rfl

def stepWith (t : Task h xs) (p : Books → Nat → List Token) (eq : p = t.path)
    (s : State t) : Policy → State t
  | .strict =>
    let ts := p s.book (hard xs)
    have same : ts = t.path s.book (hard xs) := by rw [← eq]
    let next : State t := ⟨ts,s.book,s.header,by rw [same];exact t.reaches ..,
      by rw [same];exact t.supported s.here s.ready,s.complete⟩
    prefer next (learn t coder ts next.here)
  | .explore fee =>
    let ts := p s.book fee
    prefer s (learn t coder ts (by dsimp only [ts];rw [eq];exact t.reaches ..))

theorem stepWith_eq (t : Task h xs) (p : Books → Nat → List Token) (eq : p = t.path) :
    stepWith t p eq = pass coder t := by
  subst p
  funext s policy
  cases policy <;> rfl

def Method.run (m : Method) (t : Task h xs) (order : t.graph.Ordered) (s : State t)
    (actions : List Policy) :=
  actions.foldl (stepWith t (m.path t order) (m.path_eq t order)) s

theorem Method.run_eq (m : Method) (t : Task h xs) (order : t.graph.Ordered) (s : State t)
    (actions : List Policy) : m.run t order s actions = search coder t s actions := by
  rw [run,stepWith_eq];rfl

def Method.compress (m : Method) (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :=
  let t := indexed h xs slots depth
  have sorted : t.graph.Ordered := Graph.order limits (h ++ xs).toArray slots depth
  let s := t.start sorted coder
  s.pick (m.run t sorted s actions)

theorem Method.identical (m : Method) (slots depth : Nat) (actions : List Policy) (h xs : Bytes) :
    m.compress slots depth actions h xs = Reprice.compress slots depth actions h xs := by
  exact congrArg (State.pick (first h xs slots depth)) (m.run_eq (indexed h xs slots depth)
    (Graph.order limits _ slots depth) (first h xs slots depth) actions)

end RCompress.Deflate.Reprice
