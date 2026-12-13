import RCompress.Cost.CRCCost

namespace RCompress.CRC

def tailCost (r : Nat) := if r = 0 then 0 else levels r + 1

theorem mono {a b : Nat} (le : a ≤ b) : levels a ≤ levels b :=
  (levels_iff ..).mpr (Nat.lt_of_le_of_lt le ((levels_iff ..).mp (Nat.le_refl _)))

theorem tailMono {a b : Nat} (le : a ≤ b) : tailCost a ≤ tailCost b := by
  have := mono le
  unfold tailCost
  split <;> split <;> omega

def envelope (n q : Nat) := levels (n/q) + links q + tailCost (n/q-1)

theorem covered {n d m : Nat} (pos : 0 < d) (ge : d ≤ n) (small : n ≤ m) :
    work d n ≤ envelope m (n/d) := by
  have yes := Nat.div_pos ge pos
  have lim : d ≤ m/(n/d) :=
    (Nat.le_div_iff_mul_le yes).mpr (Nat.le_trans (Nat.mul_div_le ..) small)
  have rem : n%d ≤ m/(n/d)-1 := by have := Nat.mod_lt n pos;omega
  rw [work,ite_eq_right (Nat.not_lt_of_ge ge),envelope]
  exact Nat.add_le_add (Nat.add_le_add_right (mono lim) _) (tailMono rem)

set_option maxHeartbeats 2000000 in
theorem certificate :
    (List.range 258).all (fun j => envelope 258 (j+1) ≤ 22) = true := by decide +kernel

theorem bounded {d n : Nat} (pos : 0 < d) (small : n ≤ 258) : work d n ≤ 22 := by
  by_cases ge : d ≤ n
  · apply Nat.le_trans (covered pos ge small)
    have yes := Nat.div_pos ge pos
    have lim : n/d ≤ 258 := Nat.le_trans (Nat.div_le_self ..) small
    have le := List.all_eq_true.mp certificate (n/d-1) (List.mem_range.mpr (by omega))
    simpa only [decide_eq_true_eq,Nat.sub_add_cancel yes] using le
  · rw [work,ite_eq_left (by omega : n < d)]
    exact Nat.le_trans (smallJump small) (by decide)

theorem tight : work 1 255 = 22 ∧ work 2 255 = 22 := by decide +kernel

end RCompress.CRC
