import RCompress.Algorithms.Reservation.BackwardsPlan

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p d a r x y s : Nat}

/-- Backward contraction controls the entire cumulative bill. -/
theorem spent (pos : 0 < d) (room : d ≤ factor h p d) (v : Nat) :
    (factor h p d-d)*(path h p d v).sum ≤ factor h p d*v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;simp [beginPath]
    obtain ⟨contraction,smaller⟩ := contract pos room live
    have prev := ih _ smaller
    rw [splitPath pos room live,List.sum_cons,Nat.mul_add,Nat.sub_mul]
    have scale := Nat.mul_le_mul_right v room
    rw [Nat.mul_comm (parent h p d v),Nat.mul_comm v] at contraction
    omega

theorem payment (above : d < a) (room : a*a ≤ r*(a-d))
    (low : (a-d)*s ≤ a*x) (cap : y*d ≤ a*(x+1)+d) :
    ((s+y)*d)*(a-d)+d*d ≤ r*(x+1)*(a-d) := by
  have sum := Nat.sub_add_cancel (Nat.le_of_lt above)
  have work := Nat.mul_le_mul_left d low
  have billed := Nat.mul_le_mul_right (a-d) cap
  have budget := Nat.mul_le_mul_right (x+1) room
  have exactEq : a*d*x + (a*(x+1)+d)*(a-d) + d*d = a*a*(x+1) := by grind
  grind

theorem safeEdge (pos : 0 < d) (above : d < factor h p d)
    (rate : factor h p d * factor h p d ≤ r*(factor h p d-d)) (live : 0 < y) :
    let j := parent h p d y
    Can (ratio h p r d pos) j (path h p d j).sum y := by
  intro j
  have cap := fits (y := y) (Nat.lt_trans pos above)
  have room := Nat.le_of_lt above
  rw [charges]
  refine ⟨(contract pos room live).2,cap,?_⟩
  have high := payment above rate (spent pos room j) (squeeze cap)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right ..) high)
    (Nat.sub_pos_of_lt above)

end Inverse

end RCompress.LZ.Reservation
