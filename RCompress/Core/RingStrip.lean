import RCompress.Algorithms.CyclePlan
import RCompress.Core.RingBulk

namespace RCompress.LZ.Rotate

/-- A bounded strip of original chronological cells. Arithmetic
    stays in the original coordinate system until both strips finish. -/
def strip (w base : Nat) (src : Nat → UInt8) (out : Array UInt8) (start : Nat) :
    Nat → Array UInt8
  | 0 => out
  | n+1 =>
    let updated := out.setIfInBounds (physical w base start) (src start)
    strip w base src updated (start+1) n

variable {w base y : Nat} {out : Array UInt8}

theorem strip_size (w base : Nat) (f : Nat → UInt8) (out : Array UInt8) (start n : Nat) :
    (strip w base f out start n).size = out.size := by
  induction n generalizing out start with
  | zero => rfl
  | succ n ih => rw [strip,ih,Array.size_setIfInBounds]

theorem different {x : Nat} (valid : base < w) (a : x < w) (b : y < w) (ne : x ≠ y) :
    physical w base x ≠ physical w base y := by
  intro eq
  have h := (inverse valid a).2
  rw [eq,(inverse valid b).2] at h;exact ne h.symm

theorem strip_byte (valid : base < w) (capacity : out.size = w) (inside : y < w)
    (f : Nat → UInt8) (start n : Nat) (fit : start+n ≤ w) :
    (strip w base f out start n)[physical w base y]? =
    if start ≤ y ∧ y < start+n then some (f y) else out[physical w base y]? := by
  induction n generalizing out start with
  | zero => simp [strip];omega
  | succ n ih =>
    rw [strip,ih (by simp [capacity]) _ (by omega)]
    by_cases eq : start = y
    · subst start
      rw [Array.getElem?_setIfInBounds_self,capacity]
      have bound := (inverse valid inside).1
      split <;> split <;> first | rfl | omega | split <;> first | rfl | omega
    · rw [Array.getElem?_setIfInBounds_ne (different valid (by omega) inside eq)]
      split <;> split <;> first | rfl | omega

theorem composed {c i : Nat} (valid : base < w) (cur : c < w) (room : i < w) :
    physical w (physical w base c) i = physical w base (physical w c i) := by
  unfold physical
  repeat' first | omega | split

theorem loc (base : Nat) (room : y < w) :
    Ring.loc w base (w-y) = physical w base y := by
  unfold Ring.loc physical
  split <;> split <;> omega

end RCompress.LZ.Rotate
