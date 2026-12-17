import RCompress.Algorithms.Reservation.MemoryLower

namespace RCompress.LZ.Reservation

namespace Inverse

/-- If the proposed rate falls below the inverse rule's threshold,
    then the final capacity is at most linear in the event count. -/
theorem constrained {a d v r x s n : Nat} (pos : 0 < d)
    (short : r*(a-d) < a*a) (small : x*a < v*d) (bill : s*d ≤ r*(x+1))
    (low : a*v ≤ (a-d)*s + (a+d)*n) :
    v ≤ a*r*(a-d) + n*(a*d*(a+d)) := by
  have gap := Nat.mul_le_mul_right (v*d) (show r*(a-d)+1 ≤ a*a from short)
  have lower := Nat.mul_le_mul_left (a*d) low
  have charged := Nat.mul_le_mul_left (a*(a-d)) bill
  have early := Nat.mul_le_mul_left (r*(a-d)) (Nat.le_of_lt small)
  have main : (r*(a-d)+1)*(v*d) ≤
      r*(a-d)*(v*d) + a*r*(a-d) + n*(a*d*(a+d)) := by
    calc
      _ ≤ a*a*(v*d) := gap
      _ = a*d*(a*v) := by grind
      _ ≤ a*d*((a-d)*s+(a+d)*n) := lower
      _ = a*(a-d)*(s*d) + n*(a*d*(a+d)) := by grind
      _ ≤ a*(a-d)*(r*(x+1)) + n*(a*d*(a+d)) := Nat.add_le_add_right charged _
      _ = r*(a-d)*(x*a) + a*r*(a-d) + n*(a*d*(a+d)) := by grind
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right early _) _
  rw [Nat.add_mul,Nat.one_mul] at main
  have := Nat.le_mul_of_pos_right v pos
  omega

theorem limit {h p d r v : Nat} (pos : 0 < d) (room : d ≤ factor h p d)
    (short : r*(factor h p d-d) < factor h p d*factor h p d)
    (ok : Valid (ratio h p r d pos) v (path h p d v)) :
    let a := factor h p d
    v ≤ a*r*(a-d) + (path h p d v).length*(a*d*(a+d)) := by
  rcases Nat.eq_zero_or_pos v with z|live
  · subst v;exact Nat.zero_le _
  have bill : (path h p d v).sum*d ≤ r*(parent h p d v+1) := by
    rw [splitPath pos room live] at ok ⊢
    have last := (charges pos).mp (prior ok).2
    rw [(order pos room _).last] at last
    rw [List.sum_cons,Nat.add_comm]
    exact last.2.2
  exact constrained pos short (contract pos room live).1 bill (lower pos ok)

end Inverse

end RCompress.LZ.Reservation
