import RCompress.Algorithms.Waves.StampedRows
import RCompress.Algorithms.Waves.CoverMasks

namespace RCompress.LZ.Wave.Local.Skip.Cache
variable {α : Type} (q : Cache α)

def blank (k : Nat) : Cache α :=
  ⟨q.rows,if q.rows.size ≤ k then 0 else (q.marks <<< k)%2^q.rows.size⟩

theorem constant (k : Nat) : (q.blank k).rows = q.rows := rfl

theorem shift (k : Nat) :
    q.blank k = ⟨q.rows,(q.marks <<< k)%2^q.rows.size⟩ := by
  rw [blank]
  split
  next h =>
    have div := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) q.marks
    rw [Nat.shiftLeft_eq,Nat.mod_eq_zero_of_dvd div]
  next => rfl

theorem nil (fits : q.marks < 2^q.rows.size) : q.blank 0 = q := by
  rw [shift,Nat.shiftLeft_zero,Nat.mod_eq_of_lt fits]

theorem succ (k t : Nat) : q.blank (k+1) = (q.blank k).put t [] := by
  rw [shift,shift]
  simp only [put,List.isEmpty_nil,ite_true,Marked.bit,Bool.not_true,Bool.toNat_false,
    Nat.add_zero,Nat.shiftLeft_eq,Nat.mul_mod_mod]
  rw [Nat.mul_comm 2,Nat.pow_succ,Nat.mul_assoc]

theorem clipped (k : Nat) : (q.blank k).marks < 2^q.rows.size := by
  rw [shift]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem combine (a b : Nat) : q.blank (a+b) = (q.blank a).blank b := by
  induction b with
  | zero => exact ((q.blank a).nil (q.clipped a)).symm
  | succ b ih =>
    rw [Nat.add_succ,succ q _ 0,succ (q.blank a) b 0,ih]

theorem transient (bound : q.marks < 2^q.rows.size) {k : Nat} (small : k < q.rows.size) :
    q.marks <<< k < 2^(2*q.rows.size) := by
  rw [Nat.shiftLeft_eq]
  have lt := Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos k)
  rw [← Nat.pow_add] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem cleared {p k : Nat} (ok : Clear p q.marks k) {j : Nat} (lt : j < k) :
    p &&& (q.blank j).marks = 0 := by
  have full := (clear ..).mp ok j lt
  rw [shift]
  apply Nat.eq_of_testBit_eq
  intro i
  have fresh := congrArg (fun z => Nat.testBit z i) full
  simp only [Nat.testBit_and,Nat.zero_testBit] at fresh
  simp only [Nat.testBit_and,Nat.testBit_mod_two_pow,Nat.zero_testBit]
  cases decide (i < q.rows.size) <;> simp only [Bool.false_and,Bool.true_and,Bool.and_false,fresh]

end RCompress.LZ.Wave.Local.Skip.Cache
