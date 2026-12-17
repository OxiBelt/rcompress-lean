import RCompress.Formats.Zlib.Preset.DecisionArray

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

def Fits (n bits : Nat) := ∃ save read, Represents n (2^bits) save read

theorem count32 (n : Nat) : Fits n 32 ↔ n ≤ 9 := by
  rw [Fits,optimum]
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro large
    have low := Nat.pow_le_pow_right (by decide : 0 < 11) (show 10 ≤ n by omega)
    omega
  · exact fun h => Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) h) (by decide)

theorem count64 (n : Nat) : Fits n 64 ↔ n ≤ 18 := by
  rw [Fits,optimum]
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro large
    have low := Nat.pow_le_pow_right (by decide : 0 < 11) (show 19 ≤ n by omega)
    omega
  · exact fun h => Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) h) (by decide)

def pairedBytes (n : Nat) := (n+1)/2
def denseBytes (n : Nat) := 4*blocks n

theorem room (n : Nat) :
    denseBytes n ≤ pairedBytes n ↔ 8*blocks n ≤ n+1 := by
  unfold denseBytes pairedBytes
  omega

theorem saves (n : Nat) :
    denseBytes n < pairedBytes n ↔ 8*blocks n < n := by
  unfold denseBytes pairedBytes
  omega

theorem lastLoss (limit : Nat) :
    (∀ n, limit ≤ n → denseBytes n ≤ pairedBytes n) ↔ 47 ≤ limit := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro lt
    have := ok 46 (by omega)
    unfold denseBytes pairedBytes blocks at this
    omega
  · intro bound n low
    rw [room,blocks]
    omega

theorem lastTie (limit : Nat) :
    (∀ n, limit ≤ n → denseBytes n < pairedBytes n) ↔ 65 ≤ limit := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro lt
    have := ok 64 (by omega)
    unfold denseBytes pairedBytes blocks at this
    omega
  · intro bound n low
    rw [saves,blocks]
    omega

end Signature

end RCompress.Zlib.Preset
