import RCompress.Algorithms.Matching

namespace RCompress.LZ.Bellman

variable {g h : Graph} {p : Price} {k : Kernel g p} {r : Kernel h p}
  {i j lo n u : Nat} {a b : Table}

theorem Matching.synchronize (w : Matching k r i j n) (low : lo ≤ i)
    (sizeA : a.size = n-lo+1) (sizeB : b.size = h.input.size+1)
    (inside : u ≤ n-i)
    (eq : ∀ v, u ≤ v → v ≤ n-i → window a lo (i+v) = view b (j+v)) :
    ∀ v, v ≤ n-i →
      window (k.fill lo n a (i-lo+u)) lo (i+v) = view (loop r.original b (j+u)) (j+v) := by
  have size := w.size
  have start := w.start
  induction u generalizing a b with
  | zero =>
    intro v le
    rw [untouched_slice _ _ _ _ _ _ (by omega),untouched _ _ _ _ (by omega)]
    exact eq v (Nat.zero_le _) le
  | succ u ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc j u 1,Kernel.fill,loop]
    apply ih (by simp [Kernel.set,sizeA]) (by rw [update_size,sizeB]) (by omega)
    intro v l h
    by_cases same : u = v
    · subst v
      have answer := w.answer inside (f := costs (window a lo)) (a := costs (view b))
        (fun k l h => congrArg Node.score (eq k l h))
      have left : window (k.set lo n a (i-lo+u)) lo (i+u) =
          k.chooseAt n (costs (window a lo)) (i+u) := by
        rw [window,view,Kernel.set,show i+u-lo = i-lo+u by omega,Array.getElem?_setIfInBounds_self,
          ite_eq_left (by omega),show lo+(i-lo+u) = i+u by omega];rfl
      rw [left,answer]
      simp only [view,update,Array.getElem?_setIfInBounds_self,ite_eq_left (by omega : j+u < b.size),
        Option.getD_some]
    · have lt : u+1 ≤ v := by omega
      have old := eq v lt h
      simp only [window,view,Kernel.set,update,Array.getElem?_setIfInBounds_ne
        (by omega : i-lo+u ≠ i+v-lo),Array.getElem?_setIfInBounds_ne (by omega : j+u ≠ j+v)]
      exact old

theorem Matching.tables (w : Matching k r i j n) (low : lo ≤ i) (v : Nat) (le : v ≤ n-i) :
    window (k.slice lo n) lo (i+v) = view (build r.original) (j+v) := by
  have start := w.start
  have size := w.size
  have initialEq (z : Nat) (high : n-i ≤ z) (u : z ≤ n-i) :
      window (initial (n-lo)) lo (i+z) = view (initial h.input.size) (j+z) := by
    simp [window,initial,view,show i+z-lo < n-lo+1 by omega,show j+z < h.input.size+1 by omega]
  have full := w.synchronize low (by simp [initial]) (by simp [initial]) (Nat.le_refl _) initialEq v le
  rw [show i-lo+(n-i) = n-lo by omega,← size] at full
  exact full

theorem Matching.path (w : Matching k r i j n) (low : lo ≤ i) :
    suffix (k.slice lo n) lo n i = parse r.original j := by
  let route := follow (certified r.original).2
  let table := window (k.slice lo n) lo
  have size := w.size
  have start := w.start
  have go (fuel u : Nat) (acc : List Token) (bound : u ≤ n-i) (room : n-(i+u) ≤ fuel) :
      rewind table n (i+u) acc fuel = Graph.walk route (j+u) acc := by
    induction fuel generalizing u acc with
    | zero =>
      rw [rewind,Graph.walk,dite_eq_right (by omega)]
    | succ fuel ih =>
      rw [rewind,Graph.walk]
      split
      next live =>
        have here : j+u < h.input.size := by omega
        have eq : (table (i+u)).first = route.next (j+u) :=
          congrArg Node.first (w.tables low u bound)
        have step := (route.valid _ here).1.move
        rw [dite_eq_left here,eq]
        dsimp only
        rw [Nat.add_assoc i u,Nat.add_assoc j u]
        exact ih _ _ (by omega) (by omega)
      next => rw [dite_eq_right (by omega)]
  exact go (n-i) 0 [] (Nat.zero_le _) (Nat.le_refl _)

end RCompress.LZ.Bellman
