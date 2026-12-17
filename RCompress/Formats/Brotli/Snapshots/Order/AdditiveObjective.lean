import RCompress.Formats.Brotli.Snapshots.Order.OrdinalSet

namespace RCompress.Brotli.Snapshots.OrderDP

abbrev Reward := Nat → Nat

/-- The independent objective sums a set reward on each nonempty
    prefix in increasing label order. -/
def objective (gain : Reward) (order : List Nat) :=
  ((List.range order.length).map fun i => gain (key (order.take (i+1)))).sum

/-- Store the latest assignment first. Removing a head removes
    exactly one summand from the prefix objective. -/
def score (gain : Reward) : List Nat → Nat
  | [] => 0
  | i::is => gain (key (i::is))+score gain is

theorem append (gain : Reward) (xs : List Nat) (x : Nat) :
    objective gain (xs++[x]) = objective gain xs+gain (key (xs++[x])) := by
  have same : (List.range xs.length).map (fun i => gain (key ((xs++[x]).take (i+1)))) =
      (List.range xs.length).map (fun i => gain (key (xs.take (i+1)))) := by
    apply List.map_congr_left
    intro i h
    rw [List.take_append_of_le_length (show i+1 ≤ xs.length from List.mem_range.mp h)]
  have full : (xs++[x]).take (xs.length+1) = xs++[x] :=
    List.take_of_length_le (by simp)
  rw [objective,List.length_append,List.length_singleton,List.range_succ,List.map_append,same,
    List.sum_append,List.map_singleton,List.sum_singleton,full]
  rfl

theorem straight (gain : Reward) (xs : List Nat) :
    score gain xs = objective gain xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [score,List.reverse_cons,append,ih,Nat.add_comm]
    rw [←List.reverse_cons,respects (List.reverse_perm (x::xs))]

structure Cell where
  total : Nat
  rev : List Nat
  deriving BEq,Repr,DecidableEq

def Best (gain : Reward) (xs : List Nat) (cell : Cell) :=
  cell.rev.Perm xs ∧ cell.total = score gain cell.rev ∧
  ∀ order, order.Perm xs → score gain order ≤ cell.total

theorem emptyBest (gain : Reward) : Best gain [] ⟨0,[]⟩ := by
  refine ⟨List.Perm.refl _,rfl,?_⟩
  intro order eq
  rw [List.perm_nil.mp eq]
  exact Nat.le_refl _

theorem optimal {gain : Reward} {xs : List Nat} {cell : Cell} (ok : Best gain xs cell) :
    cell.rev.reverse.Perm xs ∧ cell.total = objective gain cell.rev.reverse ∧
    ∀ order, order.Perm xs → objective gain order ≤ cell.total := by
  refine ⟨(List.reverse_perm _).trans ok.1,ok.2.1.trans (straight ..),?_⟩
  intro order h
  have upper := ok.2.2 _ ((List.reverse_perm _).trans h)
  rwa [straight,List.reverse_reverse] at upper

end RCompress.Brotli.Snapshots.OrderDP
