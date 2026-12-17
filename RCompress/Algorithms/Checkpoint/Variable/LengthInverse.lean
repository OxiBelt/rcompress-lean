import RCompress.Algorithms.Checkpoint.Variable.LengthInterval

namespace RCompress.LZ.Checkpoint.Variable

def unnumber (s : Nat) : Nat → Nat → Bytes
  | 0,i => Wire.little s i
  | d+1,i =>
    if i < count s d then unnumber s d i
    else Wire.little (s+(d+1)) (i-count s d)

variable {s d i : Nat} {x : Bytes}

theorem inverse (low : s ≤ x.length) (high : x.length ≤ s+d) :
    unnumber s d (number s x) = x := by
  induction d with
  | zero =>
    have eq : x.length = s := by omega
    rw [unnumber,number,eq,Nat.sub_self,offset,Nat.zero_add,Wire.little,
      ← eq,← Wire.unpack_length,Wire.low_value,Wire.pack_unpack]
  | succ d ih =>
    rw [unnumber]
    by_cases fits : x.length ≤ s+d
    · rw [ite_eq_left (within low fits)]
      exact ih fits
    · have eq : s+(d+1) = x.length := by omega
      have start : offset s (x.length-s) = count s d := by
        rw [count,show x.length-s = d+1 by omega]
      have price := (atLength low).1
      rw [start] at price
      rw [ite_eq_right (by omega : ¬number s x < count s d),number,start,Nat.add_sub_cancel_left,
        eq,Wire.little,← Wire.unpack_length,Wire.low_value,Wire.pack_unpack]

theorem realize (small : i < count s d) :
    s ≤ (unnumber s d i).length ∧ (unnumber s d i).length ≤ s+d ∧
      number s (unnumber s d i) = i := by
  induction d with
  | zero =>
    have cap : i < 2^(8*s) := by simpa [count,offset,radix] using small
    simp [unnumber,number,offset,Wire.unpack_little,Wire.value_low cap]
  | succ d ih =>
    rw [unnumber]
    split
    next inside =>
      obtain ⟨lo,hi,e⟩ := ih inside
      exact ⟨lo,by omega,e⟩
    next top =>
      have cap : i-count s d < 2^(8*(s+(d+1))) := by
        change i < offset s (d+1+1) at small
        rw [offset] at small
        unfold count radix at *
        omega
      simp only [Wire.little_length,number,Wire.unpack_little,Wire.value_low cap,
        Nat.add_sub_cancel_left]
      change _ ∧ _ ∧ count s d + _ = _
      omega

end RCompress.LZ.Checkpoint.Variable
