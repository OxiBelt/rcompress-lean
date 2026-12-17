import RCompress.Algorithms.Reservation.WideLink

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Wide

/-- Number of nonaligned event prices along the chosen history,
    specified on the path alone, independently of packing. -/
def corners : List Nat → Nat
  | [] => 0
  | i::xs => (if (i+xs.sum)%64 = 0 then 0 else 1) + corners xs

def walk (b : Words) (x : Position) (acc : List Nat) : Nat → List Nat × Latch
  | 0 => (acc,x.latch)
  | k+1 =>
    if x.index = 0 then (acc,x.latch)
    else walk b (previous b x) (x.index::acc) k

theorem cornerLimit (xs : List Nat) : corners xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [corners,List.length_cons];split <;> omega

variable {p : Budget} {b : Words} {t : Table} {i k : Nat} {l : Latch} {xs : List Nat}

theorem walkEq (ok : Correct p t) (image : Image t b) (inside : i < t.size)
    (best : Best p i xs) (fuel : xs.length ≤ k)
    (hold : Holds b (fee t i) l) (acc : List Nat) :
    let out := walk b ⟨i,fee t i,l⟩ acc k
    out.1 = xs.reverse ++ acc ∧ out.2.loads = l.loads+fee t i/64 ∧
      out.2.counts = l.counts+fee t i/64+corners xs := by
  induction k generalizing i l xs acc with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fuel)
    subst xs
    have z : 0 = i := best.1.1.last
    subst i
    simp [walk,zeroFee ok inside,corners]
  | succ k ih =>
    cases xs with
    | nil =>
      have z : 0 = i := best.1.1.last
      subst i
      simp [walk,zeroFee ok inside,corners]
    | cons y ys =>
      have eq : y = i := best.1.1.last
      subst y
      have low := (prior best.1).2.1
      have same : (row t i).parent = top ys := by rw [exactEntry ok inside best];rfl
      have price : fee t i = i+ys.sum := by rw [fee,exactEntry ok inside best];rfl
      obtain ⟨idx,cost,next,charge,counts⟩ := previousEq ok image inside (by omega) hold
      rw [same] at idx cost next charge counts
      rw [List.length_cons] at fuel
      have chain := ih (by omega) (parentBest best) (by omega) next (i::acc)
      dsimp only at chain ⊢
      rw [walk]
      dsimp only
      rw [ite_eq_right (by omega)]
      have rebuild : previous b ⟨i,fee t i,l⟩ =
          ⟨top ys,fee t (top ys),(previous b ⟨i,fee t i,l⟩).latch⟩ := by
        rw [← cost,← idx]
      rw [rebuild,List.reverse_cons,List.append_assoc,corners,← price]
      exact ⟨chain.1,by omega,by omega⟩

end Wide

end Marks

end RCompress.LZ.Reservation
