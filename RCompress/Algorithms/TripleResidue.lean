import RCompress.Algorithms.AdlerReset

namespace RCompress.Adler.Recover

/-- Recover a byte pair from a residue and the sum of three bytes.
    Only residues 0..14 can have two lifts below 65536. -/
def liftPair (sum code : Nat) :=
  if code < 15 ∧ 496 ≤ sum then code+modulus else code

theorem lift {x y z : Nat} (a : x < 256) (b : y < 256) (c : z < 256) :
    liftPair (x+y+z) ((y+256*z)%modulus) = y+256*z := by
  unfold liftPair modulus
  split <;> omega

def digits (w sum total : Nat) :=
  let r := difference total (w*sum%modulus)
  let value := liftPair sum r
  let y := value%256
  let z := value/256
  (sum-(y+z),y,z)

theorem exact (w : Nat) {x y z : Nat} (a : x < 256) (b : y < 256) (c : z < 256) :
    digits w ((x+y+z)%modulus) ((w*x+(w+1)*y+(w+256)*z)%modulus) = (x,y,z) := by
  have eq : w*x+(w+1)*y+(w+256)*z = w*(x+y+z)+(y+256*z) := by grind
  have small : x+y+z < modulus := by unfold modulus;omega
  simp only [digits,Nat.mod_eq_of_lt small,eq,after,lift a b c]
  simp only [Prod.mk.injEq];omega

end RCompress.Adler.Recover
