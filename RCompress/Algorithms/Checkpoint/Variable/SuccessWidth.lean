import RCompress.Algorithms.Checkpoint.Variable.SuccessCapacity
import RCompress.Algorithms.Checkpoint.PositionCap

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def bitCount (r : Nat) (ts : List Token) :=
  let s := (Credit.bill ts).seed
  let c := residual r ts
  if c ≤ s then bits s r ts else 8*c+1

theorem exactWidth (r : Nat) (ts : List Token) (b : Nat) :
    capacity r ts ≤ 2^b ↔ bitCount r ts ≤ b := by
  unfold capacity bitCount
  dsimp only
  split
  · exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)
  next high =>
    rw [leastBits,width,ite_eq_right (by omega : ¬residual r ts - (Credit.bill ts).seed = 0)]
    omega

theorem equalCut {r : Nat} {ts : List Token}
    (atSeed : residual r ts = (Credit.bill ts).seed) :
    bitCount r ts = 8*(Credit.bill ts).seed := by
  have hit : live (Credit.bill ts).seed r ts = (Credit.bill ts).seed := by simp [live,atSeed]
  simp [bitCount,atSeed,bits,dense (Nat.le_of_eq hit.symm),hit]

theorem sufficient (r : Nat) (ts : List Token) :
    bitCount r ts ≤ 8*max (Credit.bill ts).seed (residual r ts)+1 := by
  have n := extent (Credit.bill ts).seed r ts
  unfold span at n
  unfold bitCount bits
  dsimp only
  split <;> omega

theorem anyWidth (r : Nat) {ts : List Token} {p : Limits} (valid : Supported p ts)
    (cap : r ≤ p.window) :
    bitCount r ts ≤ 8*p.window+1 := by
  have bound := sufficient r ts
  have reach := valid.2
  have le := seedBound ts
  unfold residual at bound
  omega

end RCompress.LZ.Checkpoint.Variable
