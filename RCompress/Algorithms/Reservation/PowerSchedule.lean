import RCompress.Algorithms.Reservation.BinaryPredecessor

namespace RCompress.LZ.Reservation

namespace Inverse

namespace Binary

/-- Position i in reverse chronological order. Consumers must
    compare i with depth or use the checked forward operation. -/
def point (v i : Nat) := ((v+1) >>> i)-1

def event (v i : Nat) : Option Nat :=
  let k := depth v
  if i < k then some (point v (k-1-i)) else none

theorem next (v i : Nat) (live : 0 < v) : point v (i+1) = point (previous v) i := by
  rw [point,point,shifted v live,Nat.add_comm i,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (v+1) 1,Nat.pow_one]

theorem formula (v : Nat) :
    schedule v = (List.range (depth v)).map (point v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rfl
    rw [step v live,ih _ (drop v live),shorter v live,List.range_succ_eq_map,
      List.map_cons,List.map_map]
    have head : point v 0 = v := by simp [point]
    rw [head]
    congr 1
    apply List.map_congr_left
    intro i _
    exact (next v i live).symm

theorem eventEq (v i : Nat) :
    event v i = (forward 2 3 1 v)[i]? := by
  have rev : forward 2 3 1 v = (schedule v).reverse := by
    rw [schedule,path,List.reverse_reverse]
  rw [rev,event]
  split
  next live =>
    have inside : i < (schedule v).length := by rwa [length]
    rw [List.getElem?_reverse inside,length,formula,List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl
  next out =>
    rw [List.getElem?_eq_none (by rw [List.length_reverse,length];omega)]

end Binary

end Inverse

end RCompress.LZ.Reservation
