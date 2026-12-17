import RCompress.Algorithms.Reservation.PriceRecovery
import RCompress.Algorithms.Reservation.MarkedState

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

/-- Reconstruct chronological allocations. Return a bit-read count
    alongside the history so that work can be audited independently. -/
def tracePath (b : Words) (s : Pointer) (acc : List Nat) : Nat → List Nat × Nat
  | 0 => (acc,s.reads)
  | k+1 =>
    if s.index = 0 then (acc,s.reads)
    else tracePath b (back b s) (s.index::acc) k

def replay (m : Packed) := tracePath m.bits ⟨m.size-1,m.high,0⟩ [] (m.size-1)

variable {p : Budget} {t : Table} {b : Words} {i n k : Nat} {xs : List Nat}

theorem traceEq (ok : Correct p t) (image : Image t b) (inside : i < t.size)
    (best : Best p i xs) (fuel : xs.length ≤ k) (acc : List Nat) :
    tracePath b ⟨i,fee t i,n⟩ acc k = (xs.reverse ++ acc,n+fee t i) := by
  induction k generalizing i n xs acc with
  | zero =>
    have z := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fuel)
    subst xs
    have zero : 0 = i := best.1.1.last
    subst i
    rw [tracePath,zeroFee ok inside]
    rfl
  | succ k ih =>
    cases xs with
    | nil =>
      have zero : 0 = i := best.1.1.last
      subst i
      rw [tracePath,zeroFee ok inside]
      rfl
    | cons y ys =>
      have eq : y = i := best.1.1.last
      subst y
      have lt := (prior best.1).2.1
      have parent : (row t i).parent = top ys := by
        rw [exactEntry ok inside best];rfl
      rw [tracePath]
      dsimp only
      rw [ite_eq_right (by omega),oneStep ok image inside,parent]
      rw [List.length_cons] at fuel
      rw [ih (by omega) (parentBest best) (by omega),List.reverse_cons,List.append_assoc]
      have bill := (link ok inside).2
      rw [parent] at bill
      rw [bill,Nat.add_assoc]
      rfl

theorem replayEq {s : Plan.State} {m : Packed} (track : Tracks p s m)
    (size : s.rows.size = i+1) (best : Best p i xs) :
    replay m = (xs.reverse,xs.sum) := by
  have inside : i < s.rows.size := by omega
  have hi : m.high = fee s.rows i := by rw [track.high,last,size,Nat.add_sub_cancel]
  rw [replay,track.size,size,Nat.add_sub_cancel,hi,
    traceEq track.ok.valid track.image inside best best.1.1.height,
    List.append_nil,Nat.zero_add,fee,exactEntry track.ok.valid inside best]
  rfl

end Marks

end RCompress.LZ.Reservation
