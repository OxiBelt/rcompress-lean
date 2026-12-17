import RCompress.Formats.Brotli.Segmentation.PeriodicBitplanes

namespace RCompress.Brotli.Segment

namespace Joint

def Within (m : Nat) := ∀ i, m.testBit i → i < cap

def update (s d x i : Nat) := if i/s%d = 0 then i+s*x else i-s

/-- Partition the bitset by one counter digit, move each part in
    parallel and coalesce collisions by Boolean union. -/
def moveBit (s d x m : Nat) :=
  let zeros := m &&& mask s d
  (zeros <<< (s*x)) ||| ((m ^^^ zeros) >>> s)

theorem without (a b i : Nat) :
    (a ^^^ (a &&& b)).testBit i ↔ a.testBit i ∧ ¬b.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem moved {s d m : Nat} (valid : Aligned s d) (within : Within m) (x i : Nat) :
    (moveBit s d x m).testBit i ↔ ∃ j, m.testBit j ∧ update s d x j = i := by
  rw [moveBit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,without]
  constructor
  · rintro (⟨le,mem,h⟩|⟨mem,h⟩)
    · have eq := (maskBit valid (within _ mem)).mp h
      exact ⟨_,mem,by rw [update,ite_eq_left eq];omega⟩
    · have ne : (s+i)/s%d ≠ 0 := fun eq => h ((maskBit valid (within _ mem)).mpr eq)
      exact ⟨_,mem,by rw [update,ite_eq_right ne];omega⟩
  · rintro ⟨j,mem,rfl⟩
    have h := maskBit valid (within _ mem)
    rw [update]
    split
    next eq =>
      left
      rw [Nat.add_sub_cancel]
      exact ⟨by omega,mem,h.mpr eq⟩
    next ne =>
      have le : s ≤ j := by
        by_cases small : j < s
        · simp [Nat.div_eq_of_lt small] at ne
        omega
      right
      rw [Nat.add_sub_of_le le]
      exact ⟨mem,fun mark => ne (h.mp mark)⟩

theorem updateBound {s d x i : Nat} (valid : Aligned s d) (lo : x < d)
    (bound : i < cap) : update s d x i < cap := by
  rw [update]
  split
  next eq =>
    have h := Nat.mod_add_div (i/s) d
    rw [eq,Nat.zero_add] at h
    obtain ⟨positive,_,k,t⟩ := valid
    have j : i/s < d*k := (Nat.div_lt_iff_lt_mul positive).mpr (by
      rw [Nat.mul_comm (d*k),← Nat.mul_assoc,← t];exact bound)
    have less : i/s/d < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
      (by rw [Nat.mul_comm];exact j)
    have endAt := Nat.mul_le_mul_left d (Nat.succ_le_of_lt less)
    rw [Nat.mul_succ,h] at endAt
    have digit : (i+s*x)/s < d*k := by rw [Nat.add_mul_div_left _ _ positive];omega
    rw [t,Nat.mul_assoc,Nat.mul_comm s (d*k)]
    exact (Nat.div_lt_iff_lt_mul positive).mp digit
  next => omega

theorem fits {s d x m : Nat} (valid : Aligned s d) (lo : x < d) (h : Within m) :
    Within (moveBit s d x m) := by
  intro i mem
  obtain ⟨j,ok,rfl⟩ := (moved valid h x i).mp mem
  exact updateBound valid lo (h j ok)

end Joint

end RCompress.Brotli.Segment
