import RCompress.Algorithms.Reservation.InverseWindows

namespace RCompress.LZ.Reservation

namespace Inverse

namespace Binary

def schedule (v : Nat) := path 2 3 1 v

def depth (v : Nat) := (v+1).log2

def previous (v : Nat) := (v-1)/2

theorem shifted (v : Nat) (pos : 0 < v) :
    previous v + 1 = (v+1)/2 := by unfold previous;omega

theorem parentEq (v : Nat) : parent 2 3 1 v = previous v := by
  simp only [parent,previous,Nat.mul_one,show 3-1 = 2 by decide]
  omega

theorem drop (v : Nat) (pos : 0 < v) : previous v < v := by unfold previous;omega

theorem step (v : Nat) (pos : 0 < v) :
    schedule v = v :: schedule (previous v) := by
  unfold schedule
  rw [splitPath (by decide) (by decide) pos,parentEq]

theorem logHalf {n : Nat} (live : 2 ≤ n) : n.log2 = (n/2).log2+1 := by
  have half : n/2 ≠ 0 := by omega
  have yes : n ≠ 0 := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt yes,Nat.pow_succ _ ((n/2).log2+1)]
    have := Nat.lt_log2_self (n := n/2)
    omega
  · apply Nat.le_of_not_gt
    change ¬ n.log2 < (n/2).log2+1
    rw [Nat.log2_lt yes,Nat.pow_succ]
    have := Nat.log2_self_le half
    omega

theorem shorter (v : Nat) (pos : 0 < v) :
    depth v = depth (previous v) + 1 := by
  rw [depth,depth,shifted v pos,logHalf (by omega : 2 ≤ v+1)]

theorem length (v : Nat) : (schedule v).length = depth v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rfl
    rw [step v live,List.length_cons,ih _ (drop v live),shorter v live]

end Binary

end Inverse

end RCompress.LZ.Reservation
