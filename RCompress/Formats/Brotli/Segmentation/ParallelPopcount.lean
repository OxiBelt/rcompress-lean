import RCompress.Formats.Brotli.Segmentation.StripePairs

namespace RCompress.Brotli.Segment

namespace Joint

theorem lowOnly (s m : Nat) : support s (m%2^s) = support s m := by
  unfold support
  apply List.filter_congr
  intro i mem
  simp [Nat.testBit_mod_two_pow,List.mem_range.mp mem]

/-- At height h, every field is 2^h bits wide. At the next
    stage the same bits hold twice as many half-sized input fields. -/
def sweep (m n : Nat) : Nat → Nat
  | 0 => m
  | h+1 => combine (2^h) n (sweep m (2*n) h)

theorem sweepExact (m n h i : Nat) (active : i < n) :
    field (2^h) i (sweep m n h) = (support (2^h) (m >>> (2^h*i))).length := by
  induction h generalizing n i with
  | zero =>
    simp only [Nat.pow_zero,sweep,field,Nat.pow_one]
    exact exactWeight 0 _
  | succ h ih =>
    rw [sweep,Nat.pow_succ,Nat.mul_two,combinePair (Nat.two_pow_pos h) active,
      ih (2*n) (2*i) (by omega),ih (2*n) (2*i+1) (by omega),halves,lowOnly,
      ← Nat.shiftRight_add,show 2^h*(2*i) = (2^h+2^h)*i by
        rw [← Nat.mul_assoc,Nat.mul_two],
      show 2^h*(2*i+1) = (2^h+2^h)*i+2^h by
        rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_two]]

def pop (h m : Nat) := field (2^h) 0 (sweep m 1 h)

theorem popExact (h m : Nat) : pop h m = weight h m := by
  rw [pop,sweepExact _ _ _ _ (by decide),exactWeight,Nat.mul_zero,Nat.shiftRight_zero]

end Joint

end RCompress.Brotli.Segment
