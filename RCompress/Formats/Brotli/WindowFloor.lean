import RCompress.Formats.Brotli.AddressCopy
import RCompress.Formats.Brotli.Header

namespace RCompress.Brotli.Resize

def exponent (m : Nat) := max 10 ((m+15).log2+1)

def lower (old : Window) (largest : Nat) : Window :=
  ⟨exponent (min old.size largest),old.large⟩

variable {shared : Bool} {a b : Window} {n : Nat} {ss : List Site} {lz : Nat}

theorem exponent_iff (valid : b.Valid shared) :
    exponent n ≤ b.bits ↔ n ≤ b.size := by
  have lo := valid.1
  have enough := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have eq := Nat.log2_lt (n := n+15) (k := b.bits) (by omega)
  rw [exponent,Window.size]
  omega

theorem order (_x : a.Valid shared) (y : b.Valid shared) :
    a.size ≤ b.size ↔ a.bits ≤ b.bits := by
  have pos := Nat.pow_le_pow_right (by decide : 0 < 2) y.1
  constructor
  · intro le
    by_cases low : a.bits ≤ b.bits
    · exact low
    · have hi := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show b.bits+1 ≤ a.bits by omega)
      rw [Nat.pow_succ] at hi
      unfold Window.size at le
      omega
  · intro le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    unfold Window.size
    omega

theorem retract (ok : a.Valid shared) : exponent a.size = a.bits := by
  have before := (exponent_iff ok (n := a.size)).mpr (Nat.le_refl _)
  have enough := Nat.pow_le_pow_right (by decide : 0 < 2) ok.1
  have eq : a.size+15 = 2^a.bits-1 := by unfold Window.size; omega
  have hi : (a.size+15).log2 < a.bits :=
    (Nat.log2_lt (by omega)).mpr (by omega)
  have low : a.bits-1 ≤ (a.size+15).log2 := by
    rw [Nat.le_log2 (by omega)]
    have := Nat.two_pow_pos (a.bits-1)
    have step := Nat.pow_succ 2 (a.bits-1)
    rw [show (a.bits-1).succ = a.bits by have := ok.1; omega] at step
    omega
  unfold exponent at *
  omega

theorem valid (ok : a.Valid shared) (n : Nat) :
    (lower a n).Valid shared ∧ (lower a n).bits ≤ a.bits := by
  have lo := (exponent_iff ok).mpr (Nat.min_le_left a.size n)
  refine ⟨⟨Nat.le_max_left ..,?_⟩,lo⟩
  have cap := ok.2
  change if a.large then shared = true ∧ exponent (min a.size n) ≤ 62
    else exponent (min a.size n) ≤ 24
  split at cap
  next large => rw [ite_eq_left large]; exact ⟨cap.1,by omega⟩
  next small => rw [ite_eq_right small]; omega

theorem smallest (ok : a.Valid shared) (lz : Nat) (ss : List Site) :
    Stable lz a.size (lower a (bound ss)).size ss ∧
    ∀ b : Window, b.Valid shared → Stable lz a.size b.size ss →
      (lower a (bound ss)).bits ≤ b.bits := by
  obtain ⟨small,le⟩ := valid ok (bound ss)
  have back := (order small ok).mpr le
  constructor
  · rw [shrink back,← exponent_iff small]
    exact Nat.le_refl _
  · intro b vb same
    exact (exponent_iff vb).mpr ((floor lz a.size ss).2 _ same)

theorem all (x : a.Valid shared) (y : b.Valid shared) :
    Stable lz a.size b.size ss ↔
      if a.size < bound ss then b.bits = a.bits else exponent (bound ss) ≤ b.bits := by
  have order₁ := order x y
  have order₂ := order y x
  have level := exponent_iff y (n := bound ss)
  rw [alternatives]
  split <;> omega

end RCompress.Brotli.Resize
