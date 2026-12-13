import RCompress.Algorithms.TripleResidue

namespace RCompress.Adler.Recover

/-- Residues after subtracting the checksum of the known bytes. -/
def code (w i k x y z : Nat) : Nat × Nat :=
  ((x+y+z)%modulus,(w*x+(w+i)*y+(w+k)*z)%modulus)

def Good (w i k : Nat) :=
  ∀ x y z a b c, x < 256 → y < 256 → z < 256 → a < 256 → b < 256 → c < 256 →
    code w i k x y z = code w i k a b c → x = a ∧ y = b ∧ z = c

theorem works (w : Nat) : Good w 1 256 := by
  intro x y z a b c hx hy hz ha hb hc eq
  have e := congrArg (fun h => digits w h.1 h.2) eq
  simpa only [code,exact w hx hy hz,exact w ha hb hc,Prod.mk.injEq] using e

theorem collision {w i k a b : Nat} (low : 0 < a) (le : a ≤ b) (hi : b < 256)
    (ratio : k*a = i*b) : ¬ Good w i k := by
  intro good
  have eq : code w i k (b-a) 0 a = code w i k 0 b 0 := by
    have t := Nat.mul_sub w b a
    have s := Nat.mul_le_mul_left w le
    unfold code
    congr 1
    · congr 1;omega
    · simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_mul,ratio]
      congr 1;omega
  have := good _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) eq
  omega

theorem shortest {w i k : Nat} (pos : 0 < i) (less : i < k) (ok : Good w i k) : 256 ≤ k :=
  Nat.le_of_not_gt (fun hi => collision pos (Nat.le_of_lt less) hi (Nat.mul_comm k i) ok)

theorem parity {w i : Nat} (pos : 0 < i) (less : i < 256) (ok : Good w i 256) : i%2 = 1 := by
  by_cases odd : i%2 = 1
  · exact odd
  · exact False.elim (collision (by omega : 0 < i/2) (by omega : i/2 ≤ 128)
      (by decide) (by omega : 256*(i/2) = i*128) ok)

end RCompress.Adler.Recover
