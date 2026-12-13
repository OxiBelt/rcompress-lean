import RCompress.Algorithms.DemandScan
import RCompress.Algorithms.RangeTable

namespace RCompress.LZ.Bellman.Kernel
open RMQ

variable {g : Graph} {p : Price} {a : Bank} {i : Nat}

def consult (k : Kernel g p) (width : Nat) (rs : Array Run) (f : Values)
    (i : Nat) (v : Bank × Node) (s : Span) :=
  Demand.cached (plan g width) v.1 rs k.cost.lengthCost (k.cost.distanceCost s.distance) f i
    s.distance s.lo v.2 (s.hi+1-s.lo)

def row (k : Kernel g p) (width : Nat) (rs : Array Run) (f : Values) (i : Nat) (a : Bank) :=
  (k.rows i).foldl (k.consult width rs f i) (a,initialNode (offer p f i) (g.seed i))

theorem consult_eq (k : Kernel g p) {width : Nat} {f : Values}
    (v : Bank × Node) (ok : Tracked (plan g width) v.1 f (i+1) g.input.size)
    {s : Span} (m : s ∈ k.rows i) :
    let r := k.consult width k.runs f i v s
    Tracked (plan g width) r.1 f (i+1) g.input.size ∧
      r.2 = relax (g := g) k.cost f i v.2 s := by
  by_cases inside : s.lo ≤ s.hi
  · have l := (edge_copy.mp (k.legal _ _ m s.lo (Nat.le_refl _) inside).1).1.2.1
    have h := edge_copy.mp (k.legal _ _ m s.hi inside (Nat.le_refl _)).1
    have maxlen : s.hi ≤ (plan g width).horizon := h.1.2.2.2
    have fit := h.2.2.2.1
    exact Demand.cached_eq ok _ _ _ _ _ _ l (by omega) (by omega)
  · have zero : s.hi+1-s.lo = 0 := by omega
    have pos := (plan g width).positive
    rw [consult,relax,zero,Demand.cached,ite_eq_left pos]
    exact ⟨ok,rfl⟩

theorem row_eq (k : Kernel g p) {width : Nat} {f : Values}
    (ok : Tracked (plan g width) a f (i+1) g.input.size) :
    let r := k.row width k.runs f i a
    Tracked (plan g width) r.1 f (i+1) g.input.size ∧ r.2 = k.original.choose f i := by
  have fold (xs : List Span) (m : xs ⊆ k.rows i) (v : Bank × Node)
      (good : Tracked (plan g width) v.1 f (i+1) g.input.size) :
      let r := xs.foldl (k.consult width k.runs f i) v
      Tracked (plan g width) r.1 f (i+1) g.input.size ∧
        r.2 = xs.foldl (relax (g := g) k.cost f i) v.2 := by
    induction xs generalizing v with
    | nil => exact ⟨good,rfl⟩
    | cons s ss ih =>
      obtain ⟨next,eq⟩ := k.consult_eq v good (m List.mem_cons_self)
      rw [List.foldl_cons,List.foldl_cons,← eq]
      exact ih (fun _ h => m (List.mem_cons_of_mem _ h)) _ next
  exact fold _ (fun _ h => h) (a,_) ok

def back (k : Kernel g p) (width : Nat) (rs : Array Run) (a : Bank)
    (table : Table) : Nat → Table
  | 0 => table
  | j+1 =>
    let (next,v) := k.row width rs (costs (view table)) j a
    back k width rs next (table.setIfInBounds j v) j

theorem back_eq (k : Kernel g p) {width : Nat} {table : Table}
    (ok : Tracked (plan g width) a (costs (view table)) i g.input.size)
    (size : table.size = g.input.size+1) (inside : i ≤ g.input.size) :
    k.back width k.runs a table i = loop k.original table i := by
  induction i generalizing a table with
  | zero => rfl
  | succ j ih =>
    obtain ⟨after,eq⟩ := k.row_eq ok
    let next := update k.original table j
    have same (r : Nat) (lo : j < r) (_ : r ≤ g.input.size) :
        costs (view table) r = costs (view next) r := by
      simp [costs,view,next,update,Nat.ne_of_lt lo]
    rw [back,loop];dsimp only
    rw [eq]
    exact ih (after.descend same) ((update_size ..).trans size) (by omega)

def demand (k : Kernel g p) (width : Nat) :=
  k.back width k.runs (clear (plan g width) g.input.size) (initial g.input.size) g.input.size

theorem demand_eq (k : Kernel g p) (width : Nat) : k.demand width = build k.original :=
  back_eq _ ⟨_,openLedger ..⟩ (by simp [initial]) (Nat.le_refl _)

theorem valid_demand (k : Kernel g p) (width : Nat) :
    Certificate g p (view (k.demand width)) 0 := by
  rw [demand_eq];exact (certified _).2

def path (k : Kernel g p) (width i : Nat) := trace (k.valid_demand width) i

theorem path_eq (k : Kernel g p) (width i : Nat) :
    k.path width i = parse k.original i := by
  have eq (u v : Table) (a : Certificate g p (view u) 0) (b : Certificate g p (view v) 0)
      (h : u = v) : trace a i = trace b i := by subst u;rfl
  exact eq _ _ _ _ (k.demand_eq width)

end RCompress.LZ.Bellman.Kernel
