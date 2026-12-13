import RCompress.Algorithms.Mirror

namespace RCompress.LZ.Bellman

variable {g h : Graph} {p : Price} {k : Kernel g p} {r : Kernel h p}
  {i j lo n : Nat}

structure Matching (k : Kernel g p) (r : Kernel h p) (i j n : Nat) : Prop where
  start : i ≤ n
  stop : n ≤ g.input.size
  size : h.input.size = j+(n-i)
  rows : ∀ u, u < n-i →
    Span.restrict (n-(i+u)) (k.rows (i+u)) = r.rows (j+u)
  seed : ∀ u, u < n-i → g.seed (i+u) = h.seed (j+u)

theorem Kernel.legal_token (k : Kernel g p) {t : Token} (live : i < g.input.size)
    (here : t ∈ k.candidates i) : g.Allowed i t := by
  rcases List.mem_cons.mp here with rfl | later
  · exact Graph.seed_ok live
  obtain ⟨s,hit,m⟩ := List.mem_flatMap.mp later
  cases t with
  | lit => exact False.elim (Span.no_literal m)
  | copy =>
    obtain ⟨rfl,low,high⟩ := Span.mem.mp m
    exact k.legal i s hit _ low high

theorem Matching.answer (w : Matching k r i j n) {u : Nat} (inside : u < n-i)
    {f a : Values} (eq : ∀ v, u < v → v ≤ n-i → f (i+v) = a (j+v)) :
    k.chooseAt n f (i+u) = r.original.choose a (j+u) := by
  have endAt := w.size
  have live : j+u < h.input.size := by omega
  have same (t : Token) (mem : t ∈ r.candidates (j+u)) :
      offer p f (i+u) t = offer p a (j+u) t := by
    have move := (r.legal_token live mem).1.move
    rw [offer,offer,Nat.add_assoc,Nat.add_assoc j u,
      eq (u+t.size) (by omega) (by omega)]
  have fold (xs : List Token) (sub : xs ⊆ r.candidates (j+u)) (prev : Node) :
      xs.foldl (takeBest (offer p f (i+u))) prev =
        xs.foldl (takeBest (offer p a (j+u))) prev := by
    induction xs generalizing prev with
    | nil => rfl
    | cons t ts ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
      simp only [takeBest,same _ (sub List.mem_cons_self)]
  rw [Kernel.chooseAt,k.reduceAt _ _ _ _ (fun _ m => m),← Span.flat_clip,w.rows _ inside,
    w.seed _ inside,fold _ (fun _ m => List.mem_cons_of_mem _ m)]
  simp only [Kernel.original,r.fold _ _ _ (fun _ m => m),initialNode,
    same _ (show h.seed (j+u) ∈ r.candidates (j+u) from List.mem_cons_self)]

theorem untouched (solver : Solver g p) (a : Table) (n i : Nat) (hi : n ≤ i) :
    view (loop solver a n) i = view a i := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih _ (by omega)]
    simp [view,update,show n ≠ i by omega]

theorem untouched_slice (k : Kernel g p) (lo n : Nat) (a : Table) (m j : Nat) (hi : lo+m ≤ j) :
    window (k.fill lo n a m) lo j = window a lo j := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [Kernel.fill,ih _ (by omega)]
    simp [window,view,Kernel.set,show m ≠ j-lo by omega]

end RCompress.LZ.Bellman
