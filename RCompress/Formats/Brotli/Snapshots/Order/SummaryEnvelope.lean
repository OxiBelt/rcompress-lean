import RCompress.Formats.Brotli.Snapshots.Order.SummaryArea

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

theorem binaryUpper (m d : Nat) : pairs m (2^d-1) ≤ m*d := by
  induction d with
  | zero => simp [pairs]
  | succ d ih =>
    have pos := Nat.two_pow_pos d
    rw [Nat.pow_succ,show 2^d*2-1 = 2^d-1+2^d by omega,Nat.mul_succ]
    exact Nat.le_trans (block m _ pos) (Nat.add_le_add_right ih m)

theorem sumFloor (x : List Nat) (f : Nat → Nat) (lo : Nat)
    (h : ∀ i ∈ x, lo ≤ f i) : x.length*lo ≤ (x.map f).sum := by
  induction x with
  | nil => simp
  | cons y ys ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm _ lo]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun i p => h i (List.mem_cons_of_mem _ p)))

theorem blockLower {m q : Nat} (pos : 0 < q) (le : 2*q ≤ m) :
    4*pairs m (q-1)+m ≤ 4*pairs m (q-1+q) := by
  rw [pairs,pairs,List.range_add,List.map_append,List.sum_append,List.map_map,Nat.mul_add]
  apply Nat.add_le_add_left
  have positive : 0 < 2*q := by omega
  have one := Nat.div_pos le positive
  have very := Nat.mul_le_mul_left (2*q) (show 1 ≤ m/(2*q) from one)
  rw [Nat.mul_one] at very
  have exact := Nat.div_add_mod m (2*q)
  have rest := Nat.mod_lt m positive
  have base : m ≤ 4*(q*(m/(2*q))) := by
    rw [Nat.mul_assoc] at very exact
    omega
  refine Nat.le_trans base (Nat.mul_le_mul_left 4 ?_)
  conv => lhs;lhs;rw [←List.length_range (n := q)]
  apply sumFloor
  intro i hi
  simp only [Function.comp_apply]
  have lt := List.mem_range.mp hi
  exact Nat.div_le_div_left (by omega) (by omega)

theorem binaryLower (m d : Nat) (room : 2^d ≤ m) :
    m*d ≤ 4*pairs m (2^d-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have pos := Nat.two_pow_pos d
    rw [Nat.pow_succ,Nat.mul_comm] at room
    rw [Nat.pow_succ,show 2^d*2-1 = 2^d-1+2^d by omega,Nat.mul_succ]
    exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) m) (blockLower pos room)

theorem harmonic (m : Nat) : m*m.log2 ≤ 4*pairs m m ∧ pairs m m ≤ m*Narrow.space m := by
  constructor
  · by_cases z : m = 0
    · simp [z]
    have le := Nat.log2_self_le z
    exact Nat.le_trans (binaryLower m _ le)
      (Nat.mul_le_mul_left 4 (wider _ (by omega)))
  · have le := Narrow.space_iff.mp (Nat.le_refl (Narrow.space m))
    exact Nat.le_trans (wider _ (by omega)) (binaryUpper m _)

theorem envelope (len : Nat) :
    let m := budget len
    m*m.log2 + 4*m ≤ 4*taps len (periods len) ∧
    taps len (periods len) ≤ m*(1+Narrow.space m) := by
  rw [total]
  have h := harmonic (budget len)
  simp only [Nat.mul_add (budget len),Nat.mul_one]
  omega

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
