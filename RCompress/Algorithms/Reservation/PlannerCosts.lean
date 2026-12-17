import RCompress.Algorithms.Reservation.ExactPlanner

namespace RCompress.LZ.Reservation

namespace Plan

/-- These bounds apply to payload fields. They exclude container,
    address and scalar representation overhead. -/
def stride (v : Nat) := max 1 v

def priceLimit (p : Budget) (v : Nat) := min (p.cap v).writes (v*(v+1)/2)

def pack (v : Nat) (c : Cell) := c.parent + stride v * c.spent

def unpack (v x : Nat) : Cell := ⟨x / stride v, x % stride v⟩

theorem triangle {v : Nat} {xs : List Nat} (ok : Steps v xs) :
    2*xs.sum ≤ v*(v+1) := by
  induction ok with
  | zero => simp
  | @more u v xs prev lt ih =>
    have le := Nat.mul_le_mul (show u ≤ v-1 by omega) (show u+1 ≤ v by omega)
    have lower := Nat.le_mul_of_pos_right v (show 0 < v by omega)
    rw [List.sum_cons,Nat.mul_add]
    rw [Nat.sub_mul,Nat.one_mul] at le
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem bounds {p : Budget} {t : Table} {i v : Nat} (ok : Correct p t)
    (inside : i < t.size) (le : i ≤ v) :
    (row t i).parent < stride v ∧ (row t i).spent ≤ priceLimit p v := by
  obtain ⟨xs,best,cell⟩ := ok _ inside
  constructor
  · unfold stride
    rcases Nat.eq_zero_or_pos i with z|pos
    · subst i
      rw [exactEntry ok inside (origin p)]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)
    · have := (prices ok inside).2 pos
      omega
  · rw [cell,priceLimit]
    change xs.sum ≤ _
    have tri := Nat.le_trans (triangle best.1.1) (Nat.mul_le_mul le (Nat.succ_le_succ le))
    rw [Nat.succ_eq_add_one] at tri
    apply Nat.le_min.mpr
    refine ⟨?_,by omega⟩
    rcases Nat.eq_zero_or_pos i with z|pos
    · subst i
      rw [unique best (origin p)]
      exact Nat.zero_le _
    · exact Nat.le_trans (finalBill best.1 pos) (p.monotone le).2.2

theorem representation {p : Budget} {t : Table} {i v : Nat} (ok : Correct p t)
    (inside : i < t.size) (le : i ≤ v) :
    let c := row t i
    unpack v (pack v c) = c ∧ pack v c < stride v*(priceLimit p v+1) := by
  intro c
  have ⟨h,k⟩ := bounds ok inside le
  change c.parent < stride v at h
  change c.spent ≤ priceLimit p v at k
  have positive : 0 < stride v := by omega
  constructor
  · rw [unpack,pack,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt h,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · rw [pack,Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_left (stride v) k
    omega

end Plan

end RCompress.LZ.Reservation
