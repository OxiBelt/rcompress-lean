import RCompress.Algorithms.Reservation.ClipPaths
import RCompress.Algorithms.Reservation.PriceConstraints

namespace RCompress.LZ.Reservation

def powers : Nat → List Nat
  | 0 => [1]
  | i+1 => 2^(i+1) :: powers i

theorem billPowers (i : Nat) : (powers i).sum + 1 = 2*(2^i) ∧
    (powers i).length = i+1 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => rw [powers,List.sum_cons,List.length_cons,Nat.pow_succ];omega

theorem powerSchedule (i : Nat) : Valid (fixed 2 3 4) (2^i) (powers i) := by
  induction i with
  | zero =>
    exact more (start _) (by decide)
  | succ i ih =>
    apply more ih
    have := (billPowers i).1
    have pos := Nat.two_pow_pos i
    rw [Can,fixedCap,Bill.within,Nat.pow_succ]
    dsimp only
    omega

def doubling (v : Nat) := clip v (powers (v.log2+1))

theorem clipLength (n : Nat) (xs : List Nat) : (clip n xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [clip,List.length_cons]
    split
    · omega
    · exact Nat.le_refl _

theorem twiceHeld (v : Nat) : Valid (fixed 2 3 4) v (doubling v) :=
  (cut (powerSchedule (v.log2+1)) (Nat.le_of_lt Nat.lt_log2_self)).1

theorem events (v : Nat) : (doubling v).length ≤ v.log2+2 := by
  have eq := (billPowers (v.log2+1)).2
  exact (Nat.le_trans (clipLength v _) (Nat.le_of_eq eq))

theorem doublingPrices {n v : Nat} (pos : 0 < n) (room : n ≤ v) :
    let b := atDemand n (doubling v)
    b.held ≤ 2*n ∧ b.peak ≤ 3*n ∧ b.writes ≤ 4*n := by
  have ok := (twiceHeld v).2 n pos room
  rw [fixedCap] at ok
  exact ok

end RCompress.LZ.Reservation
