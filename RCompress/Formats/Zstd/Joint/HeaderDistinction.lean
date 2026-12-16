import RCompress.Formats.Zstd.Joint.LiteralState

namespace RCompress.Zstd.Joined.Stored
open RCompress.Zstd.Quotient

/-- A terminal charge with a strict last increase. -/
structure Stair where
  cut : Nat
  pay : Nat → Nat
  earlier : ∀ n, n < cut → pay n < pay cut
  steady : ∀ n, cut ≤ n → pay n = pay cut

namespace Stair

variable (s : Stair)

def key (n : Nat) := min s.cut n

def Same (x a y b : Nat) := ∀ p, a + s.pay (x+p) = b + s.pay (y+p)

theorem plateau (x : Nat) : s.pay (s.key x) = s.pay x := by
  rcases Nat.le_total s.cut x with h|h
  · rw [key,Nat.min_eq_left h,s.steady x h]
  · rw [key,Nat.min_eq_right h]

theorem advance (x p : Nat) : s.key (s.key x + p) = s.key (x+p) := by
  unfold key;omega

theorem separates {x y : Nat} (h : s.key x < s.key y) :
    ∃ p ≤ s.cut, s.pay (x+p) < s.pay (y+p) := by
  unfold key at h
  refine ⟨s.cut-1-x,by omega,?_⟩
  rw [s.steady (y+(s.cut-1-x)) (by omega)]
  exact s.earlier _ (by omega)

theorem exact (x a y b : Nat) :
    s.Same x a y b ↔ s.key x = s.key y ∧ a = b := by
  constructor
  · intro h
    have close := h s.cut
    rw [s.steady (x+s.cut) (by omega),s.steady (y+s.cut) (by omega)] at close
    refine ⟨?_,by omega⟩
    apply Nat.le_antisymm
    · by_cases le : s.key x ≤ s.key y
      · exact le
      obtain ⟨p,_,bad⟩ := s.separates (Nat.lt_of_not_ge le)
      have := h p
      omega
    · by_cases le : s.key y ≤ s.key x
      · exact le
      obtain ⟨p,_,bad⟩ := s.separates (Nat.lt_of_not_ge le)
      have := h p
      omega
  · rintro ⟨keys,rfl⟩ p
    have eq : s.key (x+p) = s.key (y+p) := by
      rw [← s.advance x,← s.advance y,keys]
    rw [← s.plateau (x+p),← s.plateau (y+p),eq]

theorem finite (x a y b : Nat) :
    (∀ p ≤ s.cut, a + s.pay (x+p) = b + s.pay (y+p)) ↔ s.Same x a y b := by
  constructor
  · intro h p
    by_cases low : p ≤ s.cut
    · exact h p low
    have eq := h s.cut (Nat.le_refl _)
    rw [s.steady (x+s.cut) (by omega),s.steady (y+s.cut) (by omega)] at eq
    rw [s.steady (x+p) (by omega),s.steady (y+p) (by omega)]
    exact eq
  · exact fun h p _ => h p

/-- A machine may release part of the toll early, but two distinct
    unsaturated counts still require distinct residual states. -/
theorem necessary {σ : Type} {code : Nat → σ} {paid : Nat → Nat} {tail : σ → Nat → Nat}
    (ok : ∀ n p, p ≤ s.cut → paid n + tail (code n) p = s.pay (n+p))
    {x y : Nat} (small : x ≤ s.cut) (other : y ≤ s.cut) (shared : code x = code y) : x = y := by
  have same : s.Same x (paid y) y (paid x) := by
    refine (s.finite ..).mp ?_
    intro p h
    rw [← ok x p h,← ok y p h,shared]
    omega
  have eq := ((s.exact ..).mp same).1
  rwa [key,key,Nat.min_eq_right small,Nat.min_eq_right other] at eq

end Stair

def literalStair (u : Bool) : Stair where
  cut := 4096
  pay := header u
  earlier n h := by
    cases u <;> by_cases low : n < 32 <;>
      simp [header,literalHeader,h,low] <;> omega
  steady n h := by
    have hi : ¬n < 32 := by omega
    simp [header,literalHeader,hi,Nat.not_lt.mpr h,Nat.min_eq_left (show 1 ≤ n by omega)]

/-- Count bytes, mode byte, initial states and the byte that includes
    the stop bit, all in bit units before flooring. -/
def overhead (n : Nat) := if n = 0 then 8 else 8*(amount n+2)+17

def sequenceStair : Stair where
  cut := 32512
  pay := overhead
  earlier n h := by
    by_cases z : n = 0
    · simp [overhead,amount,z]
    by_cases small : n < 128 <;> simp [overhead,amount,h,z,small]
  steady n h := by
    have hi : ¬n < 128 := by omega
    simp [overhead,amount,hi,Nat.not_lt.mpr h,show n ≠ 0 by omega]

end RCompress.Zstd.Joined.Stored
