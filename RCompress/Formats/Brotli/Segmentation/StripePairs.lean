import RCompress.Formats.Brotli.Segmentation.SeparatedAddition

namespace RCompress.Brotli.Segment

namespace Joint

theorem stripePair {s j : Nat} (room : j < s+s) (n i : Nat) :
    (stripe s 2 n).testBit ((s+s)*i+j) ↔ i < n ∧ j < s := by
  induction n generalizing i with
  | zero => simp [stripe]
  | succ n ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Nat.mul_two,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    cases i with
    | zero => rw [Nat.mul_zero];omega
    | succ i =>
      rw [Nat.mul_succ,show (s+s)*i+(s+s)+j-(s+s) = (s+s)*i+j by omega,
        ih i]
      omega

def lowHalves (s n m : Nat) := m &&& stripe s 2 n

theorem lowPart (m s i n : Nat) :
    field (s+s) i (lowHalves s n m) =
    if i < n then field s (2*i) m else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bits,lowHalves,Nat.testBit_and,Bool.and_eq_true]
  by_cases lo : j < s+s
  · rw [stripePair lo]
    split
    next hit =>
      rw [bits,← Nat.mul_assoc,Nat.mul_two]
      exact ⟨fun ⟨_,v,_,w⟩ => ⟨w,v⟩,fun ⟨h,v⟩ => ⟨lo,v,hit,h⟩⟩
    next miss => simp [miss]
  · split
    · rw [bits]
      exact iff_of_false (fun p => lo p.1) (fun p => by have := p.1;omega)
    · simp [lo]

theorem halfBound (m s i n : Nat) : field (s+s) i (lowHalves s n m) < 2^s := by
  rw [lowPart];split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

def combine (s n m : Nat) := lowHalves s n m + lowHalves s n (m >>> s)

theorem combinePair {s i n : Nat} (pos : 0 < s) (active : i < n) (m : Nat) :
    field (s+s) i (combine s n m) = field s (2*i) m+field s (2*i+1) m := by
  have fits := packed pos (fun k => halfBound m s k n)
    (fun k => halfBound (m >>> s) s k n)
  rw [combine,parallel fits,lowPart,lowPart,ite_eq_left active,ite_eq_left active]
  simp only [field,← Nat.shiftRight_add,Nat.mul_add,Nat.mul_one,Nat.add_comm s]

end Joint

end RCompress.Brotli.Segment
