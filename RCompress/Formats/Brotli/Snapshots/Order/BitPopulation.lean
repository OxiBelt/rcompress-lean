import RCompress.Formats.Brotli.Snapshots.Order.AdditionCount

import RCompress.Core.StairCount

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

def population (n r : Nat) := (List.range (2^n)).countP (fun m => cardinal n m == r)
def binom (n r : Nat) := if r ≤ n then Stair.volume (n-r) r else 0

theorem pascal (n r : Nat) : binom (n+1) (r+1) = binom n (r+1) + binom n r := by
  unfold binom
  rcases Nat.lt_trichotomy r n with lo|rfl|hi
  · simp only [ite_eq_left (show r+1 ≤ n from lo),ite_eq_left (Nat.le_of_lt lo),
      ite_eq_left (Nat.succ_le_succ (Nat.le_of_lt lo)),Nat.succ_sub_succ]
    rw [show n-r = n-(r+1)+1 by omega,Stair.step,Nat.add_comm]
  · simp [Stair.one]
  · simp [Nat.not_le.mpr hi,show ¬r+1 ≤ n by omega]

theorem below {n m : Nat} (lt : m < 2^n) : cardinal (n+1) m = cardinal n m := by
  simp [cardinal,members,List.range_succ,Nat.testBit_lt_two_pow lt]

theorem above {n m : Nat} (lt : m < 2^n) : cardinal (n+1) (2^n+m) = cardinal n m+1 := by
  have equal : (List.range n).filter (2^n+m).testBit = (List.range n).filter m.testBit := by
    apply List.filter_congr
    intro i hi
    have p := Nat.testBit_two_pow_mul_add 1 lt i
    simpa [List.mem_range.mp hi] using p
  simp [cardinal,members,List.range_succ,equal,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]

theorem splitCube (n r : Nat) :
    population (n+1) r = population n r +
      (List.range (2^n)).countP (fun m => cardinal n m + 1 == r) := by
  unfold population
  rw [Nat.pow_succ,Nat.mul_two,List.range_add,List.countP_append,List.countP_map]
  congr 1
  · apply List.countP_congr
    intro m h;rw [below (List.mem_range.mp h)]
  · apply List.countP_congr
    intro m h;rw [Function.comp_apply,above (List.mem_range.mp h)]

theorem census (n r : Nat) : population n r = binom n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r =>
      rw [binom,ite_eq_right (by omega : ¬ r+1 ≤ 0)]
      change ([0] : List Nat).countP (fun _ => 0 == r+1) = 0
      simp
  | succ n ih =>
    rw [splitCube,ih]
    cases r with
    | zero => simp [binom,Stair.empty]
    | succ r =>
      rw [pascal,←ih r,population]
      simp

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
