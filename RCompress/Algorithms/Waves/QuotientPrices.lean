import RCompress.Algorithms.Waves.HistorySpectrum
import RCompress.Algorithms.Waves.CeilingSearch

namespace RCompress.LZ.Wave.Rebase.Uniform
open Shortcut

/-- A height floor M and a sequence of integer hyperbolas N/k. -/
structure Curve where
  mass : Nat
  base : Nat
  deriving Repr, DecidableEq

def curve (m : Mode) (d n : Nat) : Curve :=
  ⟨rounds (2^m.stages*d) n,rounds m.width n⟩

def Curve.fee (g : Curve) (k : Nat) := max g.base (rounds k g.mass)
def Curve.stop (g : Curve) := rounds g.base g.mass

variable {d n w a b k c : Nat} {m : Mode} {g : Curve}

theorem positive (live : 0 < n) (w : Nat) : 0 < rounds w n := by
  rw [rounds,ite_eq_right (Nat.ne_of_gt live)];exact Nat.succ_pos _

theorem exchange (one : 0 < a) (two : 0 < b) :
    rounds a n ≤ b ↔ rounds b n ≤ a := by
  rw [rounds_le one,rounds_le two,Nat.mul_comm]

theorem invert (key : 0 < k) (fee : 0 < b) :
    g.fee k ≤ b ↔ g.base ≤ b ∧ rounds b g.mass ≤ k := by
  rw [Curve.fee,Nat.max_le,exchange key fee]

theorem saturation (base : 0 < g.base) (key : 0 < k) :
    g.fee k = g.base ↔ g.stop ≤ k := by
  rw [Curve.stop,← exchange key base,Curve.fee]
  omega

theorem cheaper (g : Curve) (aPos : 0 < a) (le : a ≤ b) : g.fee b ≤ g.fee a := by
  have := rounds_antitone (n := g.mass) aPos le
  unfold Curve.fee;omega

theorem product (x : 0 < a) (y : 0 < b) (n : Nat) :
    rounds (a*b) n = rounds b (rounds a n) := by
  have h (q : Nat) : rounds (a*b) n ≤ q ↔ rounds b (rounds a n) ≤ q := by
    rw [rounds_le (Nat.mul_pos x y),rounds_le y,rounds_le x,Nat.mul_comm a b,Nat.mul_assoc]
  exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))

theorem narrower (x : 0 < a) (y : 0 < b) (n : Nat) :
    rounds (min a b) n = max (rounds a n) (rounds b n) := by
  by_cases le : a ≤ b
  · rw [Nat.min_eq_left le,Nat.max_eq_left (rounds_antitone x le)]
  · have h := Nat.le_of_not_ge le
    rw [Nat.min_eq_right h,Nat.max_eq_right (rounds_antitone y h)]

theorem normalize (pos : 0 < d) (room : d ≤ c) (wide : 0 < m.width) (n : Nat) :
    price m d c n = (curve m d n).fee (c/d) := by
  have nonzero : 0 < c/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have p : 0 < 2^m.stages*d := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  rw [price,reach,Bounds.previous pos room,Nat.mul_comm (c/d),← Nat.mul_assoc,
    narrower wide (Nat.mul_pos p nonzero),product p nonzero]
  rfl

end RCompress.LZ.Wave.Rebase.Uniform

namespace RCompress.LZ.Wave.Rebase.Uniform

variable {d n c b : Nat} {m : Mode} {p : Limits} {h out : Bytes}

theorem affordable (valid : Expands p h [.copy d n] out) (wide : 0 < m.width) :
    Within [.copy d n] [m] (fun _ => 1) b c ↔
      (curve m d n).base ≤ b ∧ (rounds b (curve m d n).mass)*d ≤ c := by
  have ⟨u,_,ok,_,_⟩ := expands_cons.mp valid
  have pos := ok.2.2.1
  have live := ok.1.2.1
  have base : 0 < (curve m d n).base := positive live _
  have mass : 0 < (curve m d n).mass := positive live _
  rw [one valid wide]
  constructor
  · rintro ⟨room,low⟩
    have fee := Nat.lt_of_lt_of_le (positive live _) low
    have key : 0 < c/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    rw [normalize pos room wide,invert key fee,Nat.le_div_iff_mul_le pos] at low
    exact low
  · rintro ⟨enough,space⟩
    have room := Nat.le_trans (Nat.le_mul_of_pos_left d (positive mass b)) space
    have key : 0 < c/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    rw [normalize pos room wide,invert key (Nat.lt_of_lt_of_le base enough),
      Nat.le_div_iff_mul_le pos]
    exact ⟨room,enough,space⟩

def least (m : Mode) (d n budget : Nat) : Option Nat :=
  let g := curve m d n
  if g.base ≤ budget then some (rounds budget g.mass * d) else none

theorem least_spec (valid : Expands p h [.copy d n] out) (wide : 0 < m.width) :
    match least m d n b with
    | none => ∀ cap, ¬ Within [.copy d n] [m] (fun _ => 1) b cap
    | some x => ∀ cap, Within [.copy d n] [m] (fun _ => 1) b cap ↔ x ≤ cap := by
  by_cases ok : (curve m d n).base ≤ b <;> simp [least,ok,affordable valid wide]

end RCompress.LZ.Wave.Rebase.Uniform
