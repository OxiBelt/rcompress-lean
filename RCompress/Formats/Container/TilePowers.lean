import RCompress.Formats.Container.TileProducts

namespace RCompress.Container.Tiles.Density

/-- Shared exponent for an interval enclosing powers of positive integers. -/
structure Band where
  low : Nat
  high : Nat
  exponent : Nat
  deriving Repr, BEq

namespace Band

def square (p : Nat) (x : Band) :=
  let a := x.low*x.low
  let b := x.high*x.high
  let t := trim p b
  Band.mk (a/2^t) (Row.ceil b t) (t+(x.exponent+x.exponent))

def repeatSquare (p l h : Nat) : Nat → Band
  | 0 => ⟨l,h,0⟩
  | k+1 => square p (repeatSquare p l h k)

structure Covers (x : Band) (l h : Nat) : Prop where
  lo : x.low*2^x.exponent ≤ l
  hi : h ≤ x.high*2^x.exponent

theorem step {x : Band} {l h : Nat} (ok : Covers x l h) (p : Nat) :
    Covers (square p x) (l*l) (h*h) := by
  let t := trim p (x.high*x.high)
  have left := Nat.div_mul_le_self (x.low*x.low) (2^t)
  have right := (Row.rounds (x.high*x.high) t).1
  constructor
  · simp only [square,Nat.pow_add]
    rw [← Nat.mul_assoc _ (2^t)]
    refine Nat.le_trans (Nat.mul_le_mul_right _ left) ?_
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul ok.lo ok.lo
  · simp only [square,Nat.pow_add]
    rw [← Nat.mul_assoc _ (2^t)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ right)
    rw [Nat.mul_mul_mul_comm x.high]
    exact Nat.mul_le_mul ok.hi ok.hi

theorem encloses (p l h k : Nat) :
    Covers (repeatSquare p l h k) (l^(2^k)) (h^(2^k)) := by
  induction k with
  | zero => constructor <;> simp [repeatSquare]
  | succ k ih =>
    rw [repeatSquare,Nat.pow_succ,Nat.pow_mul,Nat.pow_mul,
      Nat.pow_two,Nat.pow_two]
    exact step ih p

def record (p l h k : Nat) :=
  let z := repeatSquare p l h k
  (decide (z.low ≠ 0),z.low.log2+z.exponent,z.high.log2+1+z.exponent)

theorem checked {p l h k u v : Nat} (ok : record p l h k = (true,u,v)) :
    2^u ≤ l^(2^k) ∧ h^(2^k) ≤ 2^v := by
  simp only [record,Prod.mk.injEq,decide_eq_true_eq] at ok
  rw [← ok.2.1,← ok.2.2,Nat.pow_add,Nat.pow_add]
  obtain ⟨left,right⟩ := encloses p l h k
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le ok.1)) left,
    Nat.le_trans right (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))⟩

end Band
end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

theorem scalar {p l h k u v t : Nat}
    (ok : Band.record p l h k = (true,u+t*2^k,v+t*2^k)) :
    2^u*(2^t)^(2^k) ≤ l^(2^k) ∧ h^(2^k) ≤ 2^v*(2^t)^(2^k) := by
  have h := Band.checked ok
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul] at h
  exact h

def biasLo : Nat := 95021684526901937699774821801445503985448118886
def biasHi : Nat := 95021684526901937699774821801445503985448118887

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem constant : 2^biasLo*(2^200)^(2^156) ≤ Ratio.left^(2^156) ∧
    Ratio.right^(2^156) ≤ 2^biasHi*(2^200)^(2^156) := by
  exact scalar (p := 208) (l := Ratio.left) (h := Ratio.right) (k := 156)
    (u := biasLo) (v := biasHi) (t := 200) (by decide +kernel)

end RCompress.Container.Tiles.Density
