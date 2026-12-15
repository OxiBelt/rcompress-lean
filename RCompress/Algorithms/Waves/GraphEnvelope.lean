import RCompress.Algorithms.Waves.ReverseJump
import RCompress.Algorithms.Waves.PeriodEnvelope

namespace RCompress.LZ.Wave.Direct

theorem charge_order {x y a b : Nat} (s : Carry) (pos : 0 < b)
    (small : x ≤ y) (capacity : b ≤ a) :
    Better (charge s a x) (charge s b y) := by
  have le : x/a ≤ y/b := (Nat.le_div_iff_mul_le pos).mpr
    (Nat.le_trans (Nat.mul_le_mul_left _ capacity) (Nat.le_trans (Nat.div_mul_le_self ..) small))
  have tail : x/a = y/b → x%a ≤ y%b := by
    intro eq
    have one := Nat.div_add_mod x a
    have two := Nat.div_add_mod y b
    rw [eq] at one
    have := Nat.mul_le_mul_right (y/b) capacity
    omega
  simp only [charge,Better];omega

theorem charge_eq {x a b : Nat} (s : Carry) (one : x < a) (two : x < b) :
    charge s a x = charge s b x := by
  rw [charge,charge,Nat.div_eq_of_lt one,Nat.div_eq_of_lt two,
    Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt two]

theorem send_order {n d e k l : Nat} (a : Carry) (pos : 0 < l)
    (first : e ≤ d) (steady : min n l ≤ min n k) :
    Better (Back.send d k n a) (Back.send e l n a) := by
  rw [Back.send,Back.send]
  split
  next fits =>
    split
    · exact Better.refl _
    · exact .inl (Nat.lt_succ_of_le (Nat.le_add_right ..))
  next large =>
    rw [ite_eq_right (by omega : ¬n ≤ e-a.used)]
    have le : n-(d-a.used)-1 ≤ n-(e-a.used)-1 := by omega
    by_cases more : l ≤ k
    · exact charge_order _ pos le more
    · rw [charge_eq a (b := l) (by omega) (by omega)]
      exact charge_order _ pos le (Nat.le_refl _)

theorem Better.suffix {a b : Carry} (le : Better a b) (z : Back) :
    z.value a ≤ z.value b := by
  unfold Better at le
  rw [Back.value,Back.value]
  split <;> split <;> omega

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

/-- Safe substitution test for two positive distances consuming
    the same length n. No assumption on the earlier occupancy. -/
def Reaches (w cap n d e : Nat) :=
  min w e ≤ min w d ∧ min n (Period.steady w cap e) ≤ min n (Period.steady w cap d)

instance (w cap n d e : Nat) : Decidable (Reaches w cap n d e) := by
  unfold Reaches;infer_instance

variable {w cap n d e : Nat} {z : Back}

theorem Reaches.profile (le : Reaches w cap n d e) (one : 0 < d) (two : 0 < e)
    (ok : Back.Good w z) :
    Back.Better (Back.copy w cap d n z) (Back.copy w cap e n z) := by
  have wide := Nat.lt_of_le_of_lt (Nat.zero_le _) ok.1
  rw [Back.exact (Back.copy_good ok ..) (Back.copy_good ok ..)]
  intro i live _
  rw [Back.copy_value ok live one,Back.copy_value ok live two]
  exact (send_order (n := n) _ (Period.positive wide two cap) le.1 le.2).suffix z

theorem saturated (positive : 0 < d) (enough : Shortcut.need w n d ≤ cap) :
    min n (Period.steady w cap d) = min n w := by
  rw [Shortcut.need,← Shortcut.fit positive] at enough
  rw [Period.steady];omega

theorem far (cover : w ≤ d) (cap n e : Nat) :
    Reaches w cap n d e := by
  unfold Reaches Period.steady Shortcut.ceiling
  omega

theorem larger (pos : 0 < d) (enough : Shortcut.need w n d ≤ cap)
    (noLess : e ≤ d) : Reaches w cap n d e := by
  rw [Reaches,saturated pos enough,Period.steady];omega

theorem ceiling (pos : 0 < d) (room : 2*w-2 ≤ cap) (le : e ≤ d) (n : Nat) :
    Reaches w cap n d e := larger pos (Nat.le_trans (Shortcut.sufficient ..) room) le

theorem nonmonotone :
    ¬Reaches 8 8 8 5 4 ∧ ¬Reaches 8 8 8 4 5 ∧
    (Period.transfer 8 8 5 8 ⟨0,8⟩).issued = 2 ∧
    (Period.transfer 8 8 4 8 ⟨0,8⟩).issued = 1 ∧
    (Period.transfer 8 8 5 4 ⟨1,1⟩).issued = 1 ∧
    (Period.transfer 8 8 4 4 ⟨1,1⟩).issued = 2 := by decide +kernel

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

theorem reversal :
    let after := testWord 4
    let a := Period.transfer 8 8 5 8 ⟨1,1⟩
    let b := Period.transfer 8 8 4 8 ⟨1,1⟩
    a.issued = b.issued ∧ (scan 8 a after).issued = 2 ∧
      (scan 8 b after).issued = 3 := by decide +kernel

end RCompress.LZ.Wave.Direct
