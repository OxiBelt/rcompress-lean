import RCompress.Formats.Brotli.Snapshots.Order.SingleThreshold

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

def utility (n required : Nat) : Reward :=
  fun m => ((List.range (bits n)).map (fun d => one n required d m)).sum

variable {n : Nat} {order xs : List Nat}

theorem value (perm : order.Perm (List.range n)) (sub : xs ⊆ List.range n) :
    objective (utility n (key xs)) order = bits n-width order xs := by
  unfold utility
  rw [distribute _ (one n (key xs)),←stair]
  apply congrArg (List.sum (α := Nat))
  exact List.map_congr_left fun _ h => oneEq perm sub (List.mem_range.mp h)

theorem balance (perm : order.Perm (List.range n)) (sub : xs ⊆ List.range n) :
    objective (utility n (key xs)) order + width order xs = bits n := by
  rw [value perm sub,Nat.sub_add_cancel (enough perm sub)]

theorem allOrNone (n required m : Nat) :
    utility n required m =
      if contains required m then
        ((List.range (bits n)).map fun d => if cardinal n m = 2^d then 1 else 0).sum
      else 0 := by
  by_cases h : contains required m
  · simp only [utility,one,atSize,h,↓reduceIte]
  · simp [utility,one,atSize,h,List.map_const',List.sum_replicate_nat]

theorem distinctPowers {x y : Nat} (eq : (2:Nat)^x = 2^y) : x = y := by
  exact Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm))

def active (n m : Nat) :=
  let k := cardinal n m
  (List.range (bits n)).any fun d => k == 2^d

theorem activated (n m : Nat) :
    active n m ↔ ∃ d, d < bits n ∧ cardinal n m = 2^d := by
  simp [active]

theorem sparse (n required m : Nat) :
    utility n required m = if active n m && contains required m then 1 else 0 := by
  rw [allOrNone]
  by_cases hit : contains required m
  · rw [ite_eq_left hit]
    by_cases used : active n m
    · obtain ⟨d,h,size⟩ := (activated ..).mp used
      have eq (i : Nat) : cardinal n m = 2^i ↔ i = d :=
        ⟨fun e => (distinctPowers (size.symm.trans e)).symm,fun e => e ▸ size⟩
      simp only [eq,hit,used,Bool.true_and,↓reduceIte]
      exact (isolated (bits n) d (fun _ => 1)).trans (ite_eq_left h)
    · have miss (i : Nat) (h : i ∈ List.range (bits n)) : cardinal n m ≠ 2^i :=
        fun e => used ((activated ..).mpr ⟨i,List.mem_range.mp h,e⟩)
      have empty := List.map_congr_left (l := List.range (bits n))
        (f := fun i => if cardinal n m = 2^i then 1 else 0) (g := fun _ => 0)
        (fun i h => ite_eq_right (miss i h))
      simp [empty,used,List.map_const',List.sum_replicate_nat]
  · simp [hit]

end Pages

end RCompress.Brotli.Snapshots.OrderDP
