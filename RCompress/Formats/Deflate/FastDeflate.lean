import RCompress.Algorithms.RangeTable
import RCompress.Pipeline.OrderEngine

namespace RCompress.LZ.Bellman.Kernel

def fixed (g : Graph) (p : Price) (sorted : g.Ordered) (ordered : OrderedPrice g.limits p)
    (parts : Separate g.limits p) : Kernel g p where
  cost := parts
  rows := g.spans
  legal := by
    intro i s mem n lo hi
    rw [Graph.spans_eq sorted] at mem
    exact Graph.thin_valid mem lo hi
  solves := (intervals g p sorted ordered parts).optimal

def orderedRows (g : Graph) (p : Price) (parts : Separate g.limits p)
    (inOrder : Nat → List Span) (eq : inOrder = g.ranked parts.distanceCost) : Kernel g p where
  cost := parts
  rows := inOrder
  legal := by
    subst inOrder
    exact fun _ _ h _ l u => Graph.ranked_valid h l u
  solves := (withRows g p parts inOrder eq).optimal

theorem ordered_eq (g : Graph) (p : Price) (parts : Separate g.limits p)
    (inOrder : Nat → List Span) (eq : inOrder = g.ranked parts.distanceCost) :
    (orderedRows g p parts inOrder eq).original = ranked g p parts := by
  subst inOrder;rfl

end RCompress.LZ.Bellman.Kernel

namespace RCompress.Deflate.Reprice.Range
open LZ Bellman RCompress.Deflate.Dynamic

variable {h xs : Bytes}

def fixed (t : Task h xs) (order : t.graph.Ordered) :=
  Kernel.fixed t.graph fixedPrice order (by rw [t.profile];exact fixed_ordered)
    (t.profile.symm ▸ Shortest.separate)

def start (t : Task h xs) (order : t.graph.Ordered) (width : Nat) : State t :=
  let k := fixed t order
  let ts := k.tokens width h.length
  learn t coder ts (Bellman.route (k.proved width) _)

theorem start_eq (t : Task h xs) (order : t.graph.Ordered) (width : Nat) :
    start t order width = t.start order coder := by
  have stable (u v) (a : t.route u) (b : t.route v) (e : u = v) :
      learn t coder u a = learn t coder v b := by subst u;rfl
  exact stable _ _ _ _ ((fixed t order).same width h.length)

def fixedRaw (slots depth width : Nat) (h xs : Bytes) :=
  let t := indexed h xs slots depth
  let k := fixed t (Graph.order limits _ slots depth)
  Packed.block 64 (k.tokens width h.length)

theorem fixed_eq (slots depth width : Nat) (h xs : Bytes) :
    fixedRaw slots depth width h xs = Shortest.write (Shortest.fast h xs slots depth) :=
  congrArg (Packed.block 64)
    ((fixed (indexed h xs slots depth) (Graph.order limits _ slots depth)).same width h.length)

@[noinline] def translated (g : Graph) (ls ds : Array Nat) (z : Nat)
    (parts : Separate g.limits (price ls ds z)) (rows : Nat → List Span)
    (same : rows = g.ranked parts.distanceCost) (width i : Nat) :=
  (Kernel.orderedRows g (price ls ds z) parts rows same).tokens width i

def path (t : Task h xs) (order : t.graph.Ordered) (width : Nat) (b : Books) (z : Nat) :=
  let ds := b.distances.toArray
  let m := Method.guided
  translated t.graph b.literals.toArray ds z (t.profile.symm ▸ separate b z)
    (m.rows t.graph ds z (m.prepare ds z)) (by
      rw [m.rows_eq t order]
      cases t with
      | mk g same _ =>
        dsimp only at same ⊢
        cases g with
        | mk l input index depth =>
          dsimp only at same ⊢
          subst l;rfl) width h.length

theorem path_eq (t : Task h xs) (order : t.graph.Ordered) (width : Nat) :
    path t order width = t.path := by
  funext b z
  rw [path,translated,Kernel.same,Kernel.ordered_eq];rfl

def final (t : Task h xs) (order : t.graph.Ordered) (width : Nat) (actions : List Policy) :=
  let initial := start t order width
  let candidate := actions.foldl
    (stepWith t (path t order width) (path_eq t order width)) initial
  initial.pick candidate

theorem final_eq (t : Task h xs) (order : t.graph.Ordered) (width : Nat) (actions : List Policy) :
    final t order width actions = output t (t.start order coder) actions := by
  rw [final,start_eq,stepWith_eq];rfl

def compress (slots depth width : Nat) (actions : List Policy) (h xs : Bytes) :=
  let t := indexed h xs slots depth
  final t (Graph.order limits _ slots depth) width actions

theorem identical (slots depth width : Nat) (actions : List Policy) (h xs : Bytes) :
    compress slots depth width actions h xs = Reprice.compress slots depth actions h xs :=
  final_eq (indexed h xs slots depth) (Graph.order limits _ slots depth) width actions

theorem roundtrip (slots depth width : Nat) (actions : List Policy) {limit : Nat}
    (fit : xs.length ≤ limit) : inflate limit (compress slots depth width actions [] xs) = some xs := by
  rw [identical];exact inflate_ok _ _ _ fit

end RCompress.Deflate.Reprice.Range
