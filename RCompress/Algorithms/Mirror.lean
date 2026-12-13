import RCompress.Algorithms.Restrict
import RCompress.Algorithms.Slice

namespace RCompress.LZ.Graph

/-- A row of the original graph, restricted to a length budget, and
    a row at a different absolute position in another graph. -/
structure Mirror (g h : Graph) (i j left : Nat) : Prop where
  same : g.limits = h.limits
  legal : ∀ t, g.Allowed i t ∧ t.size ≤ left ↔ h.Allowed j t

theorem retained_edge (h xs : Bytes) (p : Limits) (slots depth : Nat)
    (t : Token) {u : Nat} (room : u ≤ xs.length) :
    (indexed p (h++xs).toArray slots depth).Allowed (h.length+u) t ↔
    (indexed p (retain p.window h ++ xs).toArray slots depth).Allowed
      ((retain p.window h).length+u) t := by
  let old := h.take (h.length-p.window)
  have concat : old ++ retain p.window h = h := List.take_append_drop ..
  have total := congrArg List.length concat
  rw [List.length_append] at total
  have safe : old = [] ∨ p.window ≤ (retain p.window h).length+u := by
    rw [retain_length]
    by_cases enough : p.window ≤ h.length
    · right;omega
    · left;unfold old;rw [Nat.sub_eq_zero_of_le (by omega),List.take_zero]
  have eq := trim_allowed (p := p) (slots := slots) (depth := depth) (t := t)
    (xs := retain p.window h ++ xs) safe (by rw [List.length_append];omega)
  rwa [← List.append_assoc,concat,← Nat.add_assoc,total] at eq

def localGraph (a : Buffer) (p : Limits) (slots depth i n : Nat) :=
  indexed p (retain p.window (before a i) ++ segment a i n).toArray slots depth

def origin (a : Buffer) (p : Limits) (i : Nat) := (retain p.window (before a i)).length

theorem align {p : Limits} {a : Buffer} {i n : Nat} (m : 3 ≤ p.minLength) (s : i ≤ n)
    (hi : n ≤ a.size) (slots depth : Nat) (u : Nat) (le : u ≤ n-i) :
    Mirror (indexed p a slots depth) (localGraph a p slots depth i n)
      (i+u) (origin a p i + u) (n-(i+u)) := by
  refine ⟨rfl,?_⟩
  intro t
  have eq := retained_edge (before a i) (segment a i n) p slots depth t
    (u := u) (by rw [segment_size hi];exact le)
  rw [combined a s,before_length,Nat.min_eq_left (by omega : i ≤ a.size),
    ← prefix_edge m hi,allowed_at (g := indexed p a slots depth) hi] at eq
  exact Iff.trans (and_congr_right (fun _ => by omega)) eq

variable {g h : Graph} {i j left : Nat}

theorem canonical (sorted : g.Ordered) (i : Nat) :
    Span.Canonical (minimum g.limits) (g.candidates i) := by
  refine ⟨increasing ((sorted i).sublist (List.take_sublist ..)),?_⟩
  exact fun _ mem => ⟨(bounds mem).1,(bounds mem).2.1⟩

theorem Mirror.seeds (pair : Mirror g h i j left) (lt : j < h.input.size) :
    g.seed i = h.seed j := by
  have source := ((pair.legal _).mpr (seed_ok lt)).1
  have eq := literal.mp source.1
  rw [seed,eq];rfl

theorem Mirror.rows (pair : Mirror g h i j left) (og : g.Ordered) (oh : h.Ordered) :
    Span.restrict left (g.candidates i) = h.candidates j := by
  have eq := Span.lifted (canonical og i) left
  rw [pair.same] at eq
  apply Span.list_eq eq (canonical oh j)
  intro d n
  rw [Span.has_iff,Span.Has,Span.Has,span_iff,span_iff]
  exact pair.legal _

theorem Mirror.fixed (pair : Mirror g h i j left) (og : g.Ordered) (oh : h.Ordered) :
    Span.restrict left (g.spans i) = h.spans j := by
  rw [spans_eq og,spans_eq oh,thin,thin,pair.same,← pair.rows og oh]
  exact (Span.trim_restrict (fun _ mem => by rw [(bounds mem).1,pair.same];omega) _).symm

theorem Mirror.priced (pair : Mirror g h i j left) (og : g.Ordered) (oh : h.Ordered)
    (f : Nat → Nat) :
    Span.restrict left (g.ranked f i) = h.ranked f j := by
  rw [ranked,ranked,pair.same,← pair.rows og oh,← Span.reorder_restrict]
  exact (Span.trim_restrict (fun _ mem => by
    rw [(bounds ((reordered _).mp mem)).1,pair.same];omega) _).symm

end RCompress.LZ.Graph
