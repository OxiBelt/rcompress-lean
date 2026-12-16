import RCompress.Algorithms.Waves.SuffixBitmap

namespace RCompress.LZ.Wave.Local.Skip

/-- Bit i asks whether an already live suffix at i can meet any supported length
    during the next n shifts, assuming no new live row is inserted. -/
def cover (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cover p n ||| (p >>> n)

theorem meaning (p n i : Nat) :
    (cover p n).testBit i ↔ ∃ j < n, p.testBit (j+i) := by
  induction n with
  | zero => simp [cover]
  | succ n ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,ih]
    constructor
    · rintro (⟨j,lo,set⟩|set)
      · exact ⟨j,by omega,set⟩
      · exact ⟨n,by omega,set⟩
    · rintro ⟨j,lo,set⟩
      by_cases last : j = n
      · exact .inr (by rwa [← last])
      · exact .inl ⟨j,by omega,set⟩

def Clear (p m n : Nat) := cover p n &&& m = 0

theorem clear (p m n : Nat) :
    Clear p m n ↔ ∀ j < n, p &&& (m <<< j) = 0 := by
  constructor
  · intro h j lo
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases small : j ≤ i
    · by_cases hit : p.testBit i
      · have a := (meaning p n (i-j)).mpr ⟨j,lo,by rwa [Nat.add_sub_of_le small]⟩
        have no := congrArg (fun z => Nat.testBit z (i-j)) (show cover p n &&& m = 0 from h)
        simp only [Nat.testBit_and,a,Bool.true_and,Nat.zero_testBit] at no
        simp [no]
      · simp [hit]
    · simp [show ¬i ≥ j from small]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit]
    by_cases hit : (cover p n).testBit i
    · obtain ⟨j,lo,set⟩ := (meaning p n i).mp hit
      have no := congrArg (fun z => Nat.testBit z (j+i)) (h j lo)
      simp only [Nat.testBit_and,set,Bool.true_and,Nat.testBit_shiftLeft,
        Nat.add_sub_cancel_left,decide_eq_true (show j+i ≥ j by omega),Nat.zero_testBit] at no
      simp [no]
    · simp [hit]

theorem shorter {p m a b : Nat} (full : Clear p m b) (le : a ≤ b) :
    Clear p m a :=
  (clear ..).mpr (fun j h => (clear ..).mp full j (Nat.lt_of_lt_of_le h le))

end RCompress.LZ.Wave.Local.Skip
