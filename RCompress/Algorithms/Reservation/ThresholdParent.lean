import RCompress.Algorithms.Reservation.FirstQualifying
import RCompress.Algorithms.Reservation.LastOfLevel

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

variable {s : Shape} {p : Budget} {v k : Nat}

theorem last (s : Shape) (level : depth s v = k+1) :
    pivot s v k = edge s k := by
  have depthAtRoot := levels s (k+1) v
  rw [level,Nat.sub_self] at depthAtRoot
  have low := (depthIff s _ 0).mp (Nat.le_of_eq depthAtRoot)
  rw [edge] at low
  rw [pivot,Nat.eq_zero_of_le_zero low,edgeEq]

theorem bounds (s : Shape) (live : k < depth s v) :
    s.parent v ≤ pivot s v k ∧ pivot s v k < v ∧
      depth s (pivot s v k)+1 = depth s v := by
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth s v ≠ 0)
  have pos : 0 < v := by
    by_cases z : v = 0
    · subst v;rw [depthZero] at live;omega
    omega
  have low := (qualified s v k).1
  have high := monotone s v (by omega : k ≤ n)
  rw [last s eq] at high
  have smaller := (layer s eq).1
  have above := depthMono s low
  have upper := (depthIff s _ n).mpr high
  have left := depthStep s pos
  exact ⟨low,by omega,by omega⟩

def candidate (s : Shape) (v k : Nat) := v::chain s (pivot s v k)

theorem legal (ok : Applies p s) (live : k < depth s v) :
    Valid p v (candidate s v k) ∧ (candidate s v k).length = depth s v := by
  have ⟨below,lt,length⟩ := bounds s live
  have prev := best ok (pivot s v k)
  exact ⟨more prev.1 ((enough ok prev lt).mpr below),length⟩

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
