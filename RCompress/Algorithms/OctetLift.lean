import RCompress.Algorithms.OctetInverse
import RCompress.Cost.OddSpan

namespace RCompress.Adler.Recover

/-- Minimum weight at a fixed byte sum, filling the cheap positions
    first. The width of the set of possible weights is less than P. -/
def floor (i s : Nat) :=
  i*min 255 (s-255) + 256*(s-510)

theorem band {i x y z : Nat} (lt : i < 256)
    (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    floor i (x+y+z) ≤ i*y+256*z ∧
    i*y+256*z < floor i (x+y+z)+modulus ∧ i*y+256*z < 2*modulus := by
  let s := x+y+z
  let b := min 255 (s-255)
  let c := s-510
  let a := min s 255
  have sum : x+y+z = a+b+c := by unfold a b c s;omega
  have price := close (Nat.le_of_lt lt) (Nat.le_refl 256) sum hy hz
    (show a < 256 by unfold a;omega)
  have paid : i*b+256*c ≤ i*y+256*z := by
    have more : b+c ≤ y+z := by unfold b c s;omega
    have tail : c ≤ z := by unfold c s;omega
    have h := Nat.mul_le_mul_left i more
    have e := Nat.mul_le_mul_left (256-i) tail
    rw [Nat.mul_add,Nat.mul_add i y z] at h
    rw [Nat.sub_mul,Nat.sub_mul] at e
    have := Nat.mul_le_mul_right z (Nat.le_of_lt lt)
    have := Nat.mul_le_mul_right c (Nat.le_of_lt lt)
    omega
  have tiny := Nat.mul_le_mul (Nat.le_of_lt_succ lt) (Nat.le_of_lt_succ hy)
  change i*b+256*c ≤ _ ∧ i*y+256*z < i*b+256*c+modulus ∧ _
  unfold modulus
  omega

def liftOdd (i s residue : Nat) :=
  if residue < floor i s then residue+modulus else residue

theorem unmod {i x y z : Nat} (lt : i < 256)
    (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    liftOdd i (x+y+z) ((i*y+256*z)%modulus) = i*y+256*z := by
  have := band lt hx hy hz
  unfold liftOdd modulus at *
  split <;> omega

def unpack (w i s b : Nat) :=
  let residue := difference b (w*s%modulus)
  let v := liftOdd i s residue
  let y := v*inverse i%256
  let z := (v-i*y)/256
  (s-(y+z),y,z)

theorem decoded (w : Nat) {i x y z : Nat} (lt : i < 256) (odd : i%2 = 1)
    (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    unpack w i (x+y+z) ((w*x+(w+i)*y+(w+256)*z)%modulus) = (x,y,z) := by
  have e : w*x+(w+i)*y+(w+256)*z = w*(x+y+z)+(i*y+256*z) := by grind
  simp only [unpack,e,after,unmod lt hx hy hz,lowDigit lt odd hy,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < 256),Prod.mk.injEq]
  simp [Nat.add_assoc]

end RCompress.Adler.Recover
