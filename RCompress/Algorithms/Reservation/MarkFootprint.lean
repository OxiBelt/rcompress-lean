import RCompress.Algorithms.Reservation.MarkedOptimum
import RCompress.Algorithms.Reservation.PlannerCosts

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

def space (p : Budget) (v : Nat) := priceLimit p v / 64 + 1

theorem billLimit {p : Budget} {v i : Nat} {xs : List Nat}
    (ok : Valid p i xs) (le : i ≤ v) : xs.sum ≤ priceLimit p v := by
  have high := Nat.le_trans (Plan.triangle ok.1) (Nat.mul_le_mul le (Nat.succ_le_succ le))
  rw [Nat.succ_eq_add_one] at high
  rw [priceLimit]
  apply Nat.le_min.mpr
  refine ⟨?_,by omega⟩
  rcases Nat.eq_zero_or_pos i with z|pos
  · have lt := ok.1.height
    rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
    exact Nat.zero_le _
  exact Nat.le_trans (finalBill ok pos) (p.monotone le).2.2

def Footprint (p : Budget) (v bill words : Nat) :=
  words = bill/64+1 ∧ bill < 64*words ∧ 64*words ≤ bill+64 ∧ words ≤ space p v

theorem footprint {p : Budget} {v bill words : Nat} (cap : bill ≤ priceLimit p v)
    (len : words = bill/64+1) : Footprint p v bill words := by
  unfold Footprint space
  omega

variable {p : Budget} {v : Nat}

theorem successSpace {m : Packed} (ok : buildPacked p v = .ok m) :
    ∃ xs, Best p v xs ∧ m.high = xs.sum ∧ Footprint p v xs.sum m.bits.size := by
  obtain ⟨s,_,track,len⟩ := reference ok
  obtain ⟨xs,best,cell⟩ := track.ok.valid v (by omega)
  have lastCost : m.high = xs.sum := by
    rw [track.high,last,len,Nat.add_sub_cancel,fee,cell];rfl
  exact ⟨xs,best,lastCost,footprint (billLimit best.1 (Nat.le_refl _))
    (by rw [track.storage,lastCost])⟩

theorem failureSpace {f : Miss} (bad : buildPacked p v = .error f) :
    Footprint p v f.reads f.words := by
  obtain ⟨e,len,xs,best,eq⟩ := obstruction bad
  have le := (failure e).2
  exact footprint (by rw [eq];exact billLimit best.1 (by omega)) len

end Marks

end RCompress.LZ.Reservation
