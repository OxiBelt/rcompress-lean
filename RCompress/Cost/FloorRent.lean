import RCompress.Cost.FloorMeter

namespace RCompress.Deflate.Dynamic.Floor
open PrefixCode

/-- Extra bits over an idealized one-bit code for each use.
    A one-bit leaf needs half the table. A two-bit leaf needs
    one quarter. A deeper leaf pays at least one extra bit
    beyond the two-bit price when it occurs. -/
def Rent (n space excess : Nat) :=
  0 < space ∧ (64 ≤ space ∨ n ≤ excess) ∧ (32 ≤ space ∨ n+1 ≤ excess)

def excess (n w : Nat) := n*(w-1)
def area (w : Nat) := scaledUnit 7 w

theorem account {n w : Nat} (live : 0 < n → 0 < w) :
    n*w = n+excess n w ∧ (0 < n → Rent n (area w) (excess n w)) := by
  constructor
  · by_cases pos : 0 < n
    · rw [excess]
      have eq := Nat.mul_add n 1 (w-1)
      rw [show 1+(w-1) = w by have := live pos;omega,Nat.mul_one] at eq
      exact eq
    · simp [show n = 0 by omega,excess]
  · intro pos
    have nz := live pos
    by_cases one : w = 1
    · subst w;exact ⟨by decide,.inl (by decide),.inl (by decide)⟩
    by_cases two : w = 2
    · subst w;exact ⟨by decide,.inr (by simp [excess]),.inl (by decide)⟩
    have extra := Nat.mul_le_mul_left n (show 2 ≤ w-1 by omega)
    rw [area,scaledUnit,ite_eq_right (by omega)]
    exact ⟨Nat.two_pow_pos _,.inr (by unfold excess;omega),.inr (by unfold excess;omega)⟩

variable {d r h z a b c e x y w u : Nat}

theorem three (small : a+b+c ≤ 128) (left : Rent d a x) (mid : Rent r b y)
    (right : Rent h c w) (pd : 0 < d) (pr : 0 < r) (ph : 0 < h) :
    2 ≤ x+y+w ∧ (2 ≤ d → 2 ≤ h → 3 ≤ x+y+w) := by
  unfold Rent at *;omega

theorem rest (small : a+b+c ≤ 64) (left : Rent d a x) (mid : Rent r b y)
    (right : Rent h c w) : d+r+h+2 ≤ x+y+w := by
  unfold Rent at *;omega

theorem four (small : a+b+c+e ≤ 128) (left : Rent d a x) (mid : Rent r b y)
    (right : Rent h c w) (last : Rent z e u) :
    min (d+r+h+z) (min (r+h+z+2) (min (d+h+z+2) (min (d+r+z+2) (d+r+h+2)))) ≤
      x+y+w+u := by
  rcases left.2.1 with first|l
  · have := rest (by omega) mid right last;omega
  rcases mid.2.1 with second|m
  · have := rest (by omega) left right last;omega
  rcases right.2.1 with third|n
  · have := rest (by omega) left mid last;omega
  rcases last.2.1 with fourth|o
  · have := rest (by omega) left mid right;omega
  omega

end RCompress.Deflate.Dynamic.Floor
