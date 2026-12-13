import RCompress.Algorithms.TicketGrid

namespace RCompress.Brotli.Encode.Optimal.Burst.Columns
open Cache

def short (m : Config) (p : Rates) (k : Nat) := sell m p ⟨k,0⟩

def basis (m : Config) (p : Rates) (x d : Nat) :=
  (around 1 10 x d).head?.bind (short m p)

def cells (m : Config) (p : Rates) (r : Recent) :=
  let a := short m p 1
  let b := if r.last = r.second then a else basis m p r.second r.last
  grid a b (short m p 2) (short m p 3) (sell m p (numeric m.params r.last))

def select (r : Recent) (t : Four × Four) (i : Slot) :=
  let row := if i.val < 4 then t.1 else t.2
  row.choose (decide (r.last = (view r i).third)) (decide (r.last = (view r i).fourth))

def shared (m : Config) (p : Rates) (r : Recent) : Pass :=
  let t := cells m p r
  let out := Array.ofFn (select r t)
  fun i => out[i.val]'(by rw [Array.size_ofFn];exact i.isLt)

variable {m : Config} {p : Rates}

theorem one (f : Index → Price) (j : Index) : ([j].filterMap f).minOn? Ticket.cost = f j := by
  cases h : f j <;> simp [h]

theorem atMost (x d : Nat) :
    (((around 1 10 x d).map (fun k => Index.mk k 0)).filterMap (sell m p)).minOn?
      Ticket.cost = basis m p x d := by
  have low := Encode.one 1 10 x d
  rw [basis]
  generalize around 1 10 x d = xs at *
  match xs with
  | [] => rfl
  | [k] => exact one _ _
  | _::_::_ => simp at low

theorem paid (r : Recent) :
    buy m p r r.last = (spec (basis m p r.second r.last) (short m p 2)
      (short m p 3) (sell m p (numeric m.params r.last))).choose
        (decide (r.last = r.third)) (decide (r.last = r.fourth)) := by
  have present (d x k : Nat) :
      ((((if d = x then [k] else []) : List Nat).map (fun i => Index.mk i 0)).filterMap
        (sell m p)).minOn? Ticket.cost = if d = x then short m p k else none := by
    split
    · exact one _ _
    · rfl
  have head : around 0 4 r.last r.last = [0] := by simp [around]
  have zero : sell m p ⟨0,0⟩ = none := rfl
  rw [choose,buy,aliases,aliasCodes,head]
  simp only [List.map_append,List.append_assoc,List.filterMap_append,List.minOn?_append,
    present,atMost,one,decide_eq_true_eq]
  simp only [List.map_singleton,one,zero,Option.merge_none_left,merge]

theorem column (m : Config) (p : Rates) (r : Recent) (i : Slot) :
    select r (cells m p r) i = buy m p (view r i) r.last := by
  have head : basis m p r.last r.last = short m p 1 := by simp [basis,around]
  have change : (if r.last = r.second then short m p 1 else basis m p r.second r.last) =
      basis m p r.second r.last := by split <;> first | rfl | simp_all
  have eq := paid (m := m) (p := p) (view r i)
  rw [Cache.first] at eq
  rw [select,cells,grid_eq,eq]
  have second : (view r i).second = if i.val < 4 then r.last else r.second := by
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [second,change]
  split <;> simp [head]

theorem same : shared = memo := by
  funext m p r i
  simp only [shared,Array.getElem_ofFn,hit]
  exact column m p r i

end RCompress.Brotli.Encode.Optimal.Burst.Columns
