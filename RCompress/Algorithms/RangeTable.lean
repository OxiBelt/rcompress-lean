import RCompress.Algorithms.SegmentScan

namespace RCompress.LZ.Bellman

structure Kernel (g : Graph) (p : Price) where
  cost : Separate g.limits p
  rows : Nat → List Span
  legal : ∀ i s, s ∈ rows i → ∀ n, s.lo ≤ n → n ≤ s.hi → g.Allowed i (.copy s.distance n)
  solves : ∀ (f : Values) (i : Nat), i < g.input.size →
    Local g p f i ((rows i).foldl (relax (g := g) cost f i) (initialNode (offer p f i) (g.seed i)))

namespace Kernel
variable {g : Graph} {p : Price} {a : RMQ.Cache} {i : Nat}

def original (k : Kernel g p) : Solver g p :=
  ⟨fun f i => (k.rows i).foldl (relax (g := g) k.cost f i)
    (initialNode (offer p f i) (g.seed i)),k.solves⟩

def plan (g : Graph) (width : Nat) : RMQ.Plan :=
  ⟨max 1 width,by omega,g.limits.maxLength⟩

def runs (k : Kernel g p) := RMQ.build k.cost.lengthCost g.limits.maxLength

def pay (k : Kernel g p) (width : Nat) (a : RMQ.Cache) (rs : Array RMQ.Run) (f : Values)
    (i : Nat) (best : Node) (s : Span) :=
  cached (plan g width) a rs k.cost.lengthCost (k.cost.distanceCost s.distance) f i
    s.distance s.lo best (s.hi+1-s.lo)

def pick (k : Kernel g p) (width : Nat) (a : RMQ.Cache) (rs : Array RMQ.Run) (f : Values)
    (i : Nat) :=
  (k.rows i).foldl (k.pay width a rs f i) (initialNode (offer p f i) (g.seed i))

theorem pay_eq (k : Kernel g p) {width : Nat} {f : Values}
    (ok : RMQ.Live (plan g width) a f (i+1) g.input.size)
    (v : Node) {s : Span} (m : s ∈ k.rows i) :
    k.pay width a k.runs f i v s = relax (g := g) k.cost f i v s := by
  by_cases inside : s.lo ≤ s.hi
  · have l := (edge_copy.mp (k.legal _ _ m s.lo (Nat.le_refl _) inside).1).1.2.1
    have h := edge_copy.mp (k.legal _ _ m s.hi inside (Nat.le_refl _)).1
    have maxlen : s.hi ≤ (plan g width).horizon := h.1.2.2.2
    have fit := h.2.2.2.1
    exact cached_eq ok _ _ _ _ _ _ l (by omega) (by omega)
  · have zero : s.hi+1-s.lo = 0 := by omega
    have pos := (plan g width).positive
    rw [pay,relax,zero,cached,ite_eq_left pos]

theorem pick_eq (k : Kernel g p) {width : Nat} {f : Values}
    (ok : RMQ.Live (plan g width) a f (i+1) g.input.size) :
    k.pick width a k.runs f i = k.original.choose f i := by
  have loop (xs : List Span) (m : xs ⊆ k.rows i) (v : Node) :
      xs.foldl (k.pay width a k.runs f i) v = xs.foldl (relax (g := g) k.cost f i) v := by
    induction xs generalizing v with
    | nil => rfl
    | cons s ss ih =>
      rw [List.foldl_cons,List.foldl_cons,k.pay_eq ok _ (m List.mem_cons_self)]
      exact ih (fun _ h => m (List.mem_cons_of_mem _ h)) _
  exact loop _ (fun _ h => h) _

def walk (k : Kernel g p) (width : Nat) (rs : Array RMQ.Run) (a : RMQ.Cache)
    (table : Table) : Nat → Table
  | 0 => table
  | j+1 =>
    let next := k.pick width a rs (costs (view table)) j
    let cache := RMQ.push (plan g width) a j next.score
    walk k width rs cache (table.setIfInBounds j next) j

theorem walk_eq (k : Kernel g p) {width : Nat} {table : Table}
    (ok : RMQ.Live (plan g width) a (costs (view table)) i g.input.size)
    (size : table.size = g.input.size+1) (inside : i ≤ g.input.size) :
    k.walk width k.runs a table i = loop k.original table i := by
  induction i generalizing a table with
  | zero => rfl
  | succ j ih =>
    rw [walk,loop,k.pick_eq ok]
    let next := update k.original table j
    have same (r : Nat) (lo : j < r) (_ : r ≤ g.input.size) :
        costs (view table) r = costs (view next) r := by
      simp [costs,view,next,update,Nat.ne_of_lt lo]
    have ready := RMQ.survives ok same
    have hit : costs (view next) j = (k.original.choose (costs (view table)) j).score := by
      simp [costs,view,next,update,show j < table.size by omega]
    rw [hit] at ready
    exact ih ready ((update_size ..).trans size) (by omega)

def fast (k : Kernel g p) (width : Nat) :=
  let layout := plan g width
  let tape := RMQ.push layout (RMQ.blank layout) g.input.size 0
  k.walk width k.runs tape (initial g.input.size) g.input.size

theorem identical (k : Kernel g p) (width : Nat) : k.fast width = build k.original := by
  let f := costs (view (initial g.input.size))
  have ok := RMQ.begin_ok (plan g width) f g.input.size
  have start := RMQ.survives ok (g := f) (fun _ _ _ => rfl)
  have zero : f g.input.size = 0 := by simp [f,costs,view,initial,terminal]
  rw [zero] at start
  exact walk_eq _ start (by simp [initial]) (Nat.le_refl _)

theorem proved (k : Kernel g p) (width : Nat) : Certificate g p (view (k.fast width)) 0 := by
  rw [identical];exact (certified _).2

def tokens (k : Kernel g p) (width i : Nat) := trace (k.proved width) i

theorem same (k : Kernel g p) (width i : Nat) :
    k.tokens width i = parse k.original i := by
  have eq (u v : Table) (a : Certificate g p (view u) 0) (b : Certificate g p (view v) 0)
      (h : u = v) : trace a i = trace b i := by subst u;rfl
  exact eq _ _ _ _ (k.identical width)

end Kernel
end RCompress.LZ.Bellman
