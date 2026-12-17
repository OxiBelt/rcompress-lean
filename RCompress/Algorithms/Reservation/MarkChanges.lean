import RCompress.Algorithms.Reservation.GrowthWords

namespace RCompress.LZ.Reservation

namespace Marks

def marked (b : Words) (i : Nat) := (word b (i/64)).toNat.testBit (i%64)

def mark (b : Words) (k : Nat) :=
  let q := k/64
  put b q (word b q ||| UInt64.ofNat (2^(k%64)))

theorem change (b : Words) (k i : Nat) :
    marked (mark b k) i = (marked b i || decide (k = i)) := by
  simp only [marked,mark,wordPut]
  split
  next same =>
    have fit : 2^(k%64) < UInt64.size :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt _ (by decide))
    have cast : (UInt64.ofNat (2^(k%64))).toNat = 2^(k%64) := UInt64.toNat_ofNat_of_lt fit
    rw [UInt64.toNat_or,cast,Nat.testBit_or,
      Nat.testBit_two_pow,same]
    have eq : (k%64 = i%64) ↔ k = i := by omega
    simp only [eq]
  next other =>
    have diff : k ≠ i := by omega
    simp [diff]

theorem markedSize (b : Words) (k : Nat) :
    (mark b k).size = max b.size (k/64+1) := sizePut ..

theorem emptyBits (i : Nat) : marked #[] i = false := by
  simp [marked,word]

end Marks

end RCompress.LZ.Reservation
