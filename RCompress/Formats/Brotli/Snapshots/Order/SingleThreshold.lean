import RCompress.Formats.Brotli.Snapshots.Order.CountIntervals

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

def atSize (n k : Nat) (fee : Reward) : Reward :=
  fun m => if cardinal n m = k then fee m else 0

def one (n required d : Nat) : Reward :=
  atSize n (2^d) (fun m => if contains required m then 1 else 0)

variable {n : Nat} {order xs : List Nat}

theorem once (perm : order.Perm (List.range n)) {k : Nat} (pos : 0 < k) (fit : k ≤ n)
    (f : Reward) : objective (atSize n k f) order = f (key (order.take k)) := by
  have len : order.length = n := by simpa using perm.length_eq
  have eq : (List.range n).map (fun i => atSize n k f (key (order.take (i+1)))) =
      (List.range n).map (fun i => if i = k-1 then f (key (order.take (i+1))) else 0) := by
    apply List.map_congr_left
    intro i h
    rw [atSize,rankSize perm (List.mem_range.mp h)]
    by_cases same : i+1 = k
    · rw [ite_eq_left same,ite_eq_left (by omega : i = k-1)]
    · rw [ite_eq_right same,ite_eq_right (by omega : i ≠ k-1)]
  rw [objective,len,eq,isolated n (k-1) (fun i => f (key (order.take (i+1)))),
    ite_eq_left (by omega : k-1 < n),Nat.sub_add_cancel pos]

theorem oneEq (perm : order.Perm (List.range n)) (sub : xs ⊆ List.range n)
    {d : Nat} (active : d < bits n) :
    objective (one n (key xs) d) order = if width order xs ≤ d then 1 else 0 := by
  rw [one,once perm (Nat.two_pow_pos _) (Nat.le_of_lt (power.mp active))]
  have h := marked perm sub d
  split
  next yes => rw [ite_eq_left (h.mp yes)]
  next no => rw [ite_eq_right (mt h.mpr no)]

theorem upper {n m d x : Nat} : one n x d m ≤ 1 := by
  simp only [one,atSize]
  split
  · split <;> omega
  · omega

end Pages

end RCompress.Brotli.Snapshots.OrderDP
