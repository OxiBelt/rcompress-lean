import RCompress.Algorithms.SharedIntervals

namespace RCompress.Shared.Routing
open Brotli

structure Cell where
  base : Nat
  dict : Dictionary
  deriving Repr, BEq

def cells (n base : Nat) : List Dictionary → List Cell
  | [] => []
  | d::ds => ⟨base,d⟩ :: cells n (base+d.capacity n) ds

abbrev Row := Array Cell

def row (n : Nat) (ds : List Dictionary) : Row := (cells n 0 ds).toArray

/-- Correctness of a contiguous array view without copying a subarray. -/
def View (n : Nat) (table : Row) (i base : Nat) (ds : List Dictionary) :=
  ∀ j, ∀ h : j < ds.length,
    table[i+j]? = some ⟨base + mass n (ds.take j),ds[j]⟩

variable {n base i k : Nat} {ds : List Dictionary} {table : Row}

theorem cells_size (n base : Nat) (ds : List Dictionary) :
    (cells n base ds).length = ds.length := by
  induction ds generalizing base <;> simp [cells, *]

theorem row_size (n : Nat) (ds : List Dictionary) : (row n ds).size = ds.length :=
  by simp [row,cells_size]

theorem cells_at (n base : Nat) (ds : List Dictionary) (j : Nat) (h : j < ds.length) :
    (cells n base ds)[j]? = some ⟨base + mass n (ds.take j),ds[j]⟩ := by
  induction ds generalizing j base with
  | nil => contradiction
  | cons d ds ih =>
    cases j with
    | zero => simp [cells,mass]
    | succ j =>
      rw [cells,List.getElem?_cons_succ,ih _ _ (Nat.succ_lt_succ_iff.mp h)]
      simp [mass,Nat.add_assoc]

theorem view_row (n : Nat) (ds : List Dictionary) : View n (row n ds) 0 0 ds := by
  intro j h
  rw [row,Nat.zero_add,List.getElem?_toArray,cells_at n 0 ds j h]

theorem View.take (h : View n table i base ds) (k : Nat) :
    View n table i base (ds.take k) := by
  intro j lt
  rw [List.length_take] at lt
  rw [h j (by omega),List.take_take,Nat.min_eq_left (by omega)]
  simp

theorem View.drop (h : View n table i base ds) (k : Nat) :
    View n table (i+k) (base + mass n (ds.take k)) (ds.drop k) := by
  intro j lt
  rw [List.length_drop] at lt
  rw [Nat.add_assoc,h (k+j) (by omega),List.take_add,mass_append,List.getElem_drop,
    Nat.add_assoc]

structure Probe where
  value : Option Bytes
  reads : Nat
  deriving Repr, BEq, Inhabited

def Probe.tick (p : Probe) : Probe := {p with reads := p.reads + 1}

def leaf (n : Nat) (a : Row) (idx id : Nat) : Probe :=
  ⟨(a[idx]?).bind (fun c => c.dict.get n (id-c.base)),1⟩

/-- Split by number of entries, even for dictionaries of zero capacity.
    A tie at the boundary always descends into the right child. -/
def seek (n : Nat) (a : Row) (id i len : Nat) : Nat → Probe
  | 0 => if len = 0 then ⟨none,0⟩ else leaf n a i id
  | fuel+1 =>
    if len = 0 then ⟨none,0⟩
    else if len = 1 then leaf n a i id
    else
      let mid := len/2
      match a[i+mid]? with
      | none => ⟨none,1⟩
      | some c =>
        if id < c.base then (seek n a id i mid fuel).tick
        else (seek n a id (i+mid) (len-mid) fuel).tick

theorem reads (n : Nat) (a : Row) (id i len fuel : Nat) :
    (seek n a id i len fuel).reads ≤ fuel+1 := by
  induction fuel generalizing i len with
  | zero => rw [seek];split <;> simp [leaf]
  | succ fuel ih =>
    rw [seek]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    simp only
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    split <;> exact Nat.succ_le_succ (ih _ _)

end RCompress.Shared.Routing
