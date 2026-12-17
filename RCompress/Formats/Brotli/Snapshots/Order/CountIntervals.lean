import RCompress.Formats.Brotli.Snapshots.Order.PrefixVolume
import RCompress.Formats.Brotli.Snapshots.Order.AdditiveObjective

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_add]

theorem distribute {α : Type} (xs : List α) (f : α → Reward) (order : List Nat) :
    objective (fun m => (xs.map fun x => f x m).sum) order =
    (xs.map (fun x => objective (f x) order)).sum :=
  sum_swap (List.range order.length) xs (fun i x => f x (key (order.take (i+1))))

theorem isolated (n j : Nat) (f : Nat → Nat) :
    ((List.range n).map (fun i => if i = j then f i else 0)).sum =
    if j < n then f j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
    rcases Nat.lt_trichotomy j n with lt|rfl|gt
    · simp [lt,Nat.lt_succ_of_lt lt,Nat.ne_of_gt lt]
    · simp
    · simp [Nat.ne_of_lt gt,Nat.not_lt.mpr gt,Nat.not_lt.mpr (Nat.le_of_lt gt)]

theorem stair (n k : Nat) :
    ((List.range n).map (fun d => if k ≤ d then 1 else 0)).sum = n-k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
    split <;> omega

end Pages

end RCompress.Brotli.Snapshots.OrderDP
