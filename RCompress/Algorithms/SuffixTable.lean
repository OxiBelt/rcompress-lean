import RCompress.Spec.Bellman

namespace RCompress.LZ.Bellman

/-- An oracle for one row only. Its proof is for every suffix price
    vector, not just vectors attained in one experiment. -/
structure Solver (g : Graph) (p : Price) where
  choose : Values → Nat → Node
  optimal : ∀ value i, i < g.input.size → Local g p value i (choose value i)

abbrev Table := Array Node

def view (a : Table) : View := fun i => a[i]?.getD terminal

variable {g : Graph} {p : Price} {a : Table} {i : Nat}

def update (solver : Solver g p) (a : Table) (i : Nat) :=
  let answer := solver.choose (costs (view a)) i
  a.setIfInBounds i answer

theorem update_size (solver : Solver g p) (a : Table) (i : Nat) :
    (update solver a i).size = a.size := by simp [update]

theorem update_valid (solver : Solver g p) (size : a.size = g.input.size+1)
    (inside : i < g.input.size) (ok : Certificate g p (view a) (i+1)) :
    Certificate g p (view (update solver a i)) i := by
  apply ok.extend inside
  · have eq : view (update solver a i) i = solver.choose (costs (view a)) i := by
      simp [update,view,show i < a.size by omega]
    rw [eq]
    exact solver.optimal _ _ inside
  · intro j lt _
    simp [view,update,Nat.ne_of_lt lt]

def loop (solver : Solver g p) (a : Table) : Nat → Table
  | 0 => a
  | k+1 => loop solver (update solver a k) k

theorem loop_valid (solver : Solver g p) (size : a.size = g.input.size+1)
    (range : i ≤ g.input.size) (ok : Certificate g p (view a) i) :
    (loop solver a i).size = g.input.size+1 ∧ Certificate g p (view (loop solver a i)) 0 := by
  induction i generalizing a with
  | zero => exact ⟨size,ok⟩
  | succ i ih =>
    rw [loop]
    exact ih ((update_size ..).trans size) (by omega) (update_valid solver size range ok)

def initial (n : Nat) := Array.replicate (n+1) terminal

def build (solver : Solver g p) := loop solver (initial g.input.size) g.input.size

theorem certified (solver : Solver g p) :
    (build solver).size = g.input.size+1 ∧ Certificate g p (view (build solver)) 0 := by
  apply loop_valid solver (by simp [initial]) (Nat.le_refl _)
  refine ⟨?_,by intros;omega⟩
  simp [initial,view,terminal]

def parse (solver : Solver g p) (i : Nat) := trace (certified solver).2 i

theorem parse_valid (solver : Solver g p) (i : Nat) : g.Route i (parse solver i) :=
  route (certified solver).2 _

theorem parse_min (solver : Solver g p) (inside : i ≤ g.input.size) {ts : List Token}
    (other : g.Route i ts) : sum p (parse solver i) ≤ sum p ts :=
  optimal (certified solver).2 inside other

theorem cost_at (solver : Solver g p) (inside : i ≤ g.input.size) :
    sum p (parse solver i) = (view (build solver) i).score :=
  price (certified solver).2 _ inside

/-- Reference row solver by expanding every admissible length and
    distance. The literal seed makes the choice total off the graph. -/
def exhaustive (g : Graph) (p : Price) : Solver g p where
  choose suffix i :=
    let chosen := (g.seed i :: g.edges i).minOn (offer p suffix i) (by simp)
    ⟨offer p suffix i chosen,chosen⟩
  optimal := by
    intro suffix i live
    refine ⟨?_,rfl,?_⟩
    · have member := List.minOn_mem (xs := g.seed i :: g.edges i)
        (f := offer p suffix i) (h := by simp)
      exact (List.mem_cons.mp member).elim (fun eq => eq.symm ▸ Graph.seed_ok live) Graph.edges_iff.mp
    · intro t valid
      exact List.apply_minOn_le_of_mem (f := offer p suffix i) (List.mem_cons_of_mem (g.seed i) (Graph.edges_iff.mpr valid))

theorem agree (a b : Solver g p) (live : i ≤ g.input.size) :
    sum p (parse a i) = sum p (parse b i) :=
  Nat.le_antisymm (parse_min a live (parse_valid b i)) (parse_min b live (parse_valid a i))

theorem global_min {limits : Limits} {a : Buffer} {slots depth : Nat}
    (solver : Solver (Graph.indexed limits a slots depth) p)
    (minimum : 3 ≤ limits.minLength) (wide : limits.window ≤ depth) (live : i ≤ a.size)
    {ts : List Token} (spec : Parse limits a i ts) :
    sum p (parse solver i) ≤ sum p ts :=
  parse_min solver live ((Graph.complete_iff minimum wide).mpr spec)

end RCompress.LZ.Bellman
