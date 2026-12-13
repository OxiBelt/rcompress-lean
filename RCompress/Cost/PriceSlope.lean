import RCompress.Algorithms.CompileDual

namespace RCompress.Brotli.Run.Dual

def gain (c : Curve) (p : Nat) := c.value p - p*32
def top (c : Curve) := (rightmost c).intercept / 14

variable {p j : Nat} {c : Curve}

theorem high (low : (tangent p c).slots ≤ 32) (le : p ≤ j) :
    gain c j ≤ gain c p := by
  obtain ⟨atP,other⟩ := support c p
  have bound := Nat.le_trans (other j) (Nat.le_refl _)
  have next := Nat.mul_le_mul_left (j-p) low
  rw [Nat.sub_mul] at next
  have cost := Nat.mul_le_mul_right (tangent p c).slots le
  unfold Line.value at atP bound
  unfold gain
  omega

theorem low (high : 32 ≤ (tangent p c).slots) (le : j ≤ p) :
    gain c j ≤ gain c p := by
  obtain ⟨atP,other⟩ := support c p
  have cost := Nat.mul_le_mul_right (tangent p c).slots le
  have bound := other j
  have next := Nat.mul_le_mul_left (p-j) high
  rw [Nat.sub_mul (k := (tangent p c).slots)] at next
  unfold Line.value at atP bound
  unfold gain
  omega

theorem global (k : Nat) (done : (tangent p c).slots = 32) : gain c k ≤ gain c p := by
  rcases Nat.le_total p k with lower|upper
  · exact high (Nat.le_of_eq done) lower
  · exact low (Nat.le_of_eq done.symm) upper

theorem outside (cap : (rightmost c).slots ≤ 18) (above : top c < p) :
    gain c p = 0 := by
  unfold top at above
  have more := max_line c p
  have upper := Nat.mul_le_mul_left p cap
  unfold gain
  unfold Line.value at more
  omega

structure Peak where
  price : Nat
  score : Nat
  probes : Nat
  deriving Repr, Inhabited, DecidableEq

def sample (p : Nat) (line : Line) : Peak :=
  ⟨p,line.value p - p*32,1⟩

def prefer (x y : Peak) : Peak :=
  let n := x.probes+y.probes
  if x.score < y.score then {y with probes := n} else {x with probes := n}

def Valid (c : Curve) (x : Peak) := x.score = gain c x.price

theorem sample_ok (p : Nat) (c : Curve) : Valid c (sample p (tangent p c)) := by
  simp [Valid,sample,gain,(support c p).1]

theorem choose_ok {x y : Peak} (a : Valid c x) (b : Valid c y) :
    Valid c (prefer x y) ∧ (prefer x y).score = max x.score y.score ∧
    (prefer x y).probes = x.probes+y.probes := by
  simp only [prefer,Valid] at *
  split <;> simp [a,b] <;> omega

end RCompress.Brotli.Run.Dual
