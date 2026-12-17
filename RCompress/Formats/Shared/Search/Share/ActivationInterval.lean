import RCompress.Formats.Shared.Search.Share.ProbeTariff

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

/-- An isolated nonempty class with W words, T ranks and Q queries
    passing the extent and affix gates. Strict comparison avoids setup on ties. -/
def openAt (w t q : Nat) :=
  w + t*q < min (w*t*q) (4*t+w*q)

instance (w t q : Nat) : Decidable (openAt w t q) := by unfold openAt;infer_instance

theorem single (n : Nat) (j : Job) (xs : List Bytes) (w : Nat) :
    let model := prices {} w n xs j.shape.family
    active (model.decideFamily [j]) [j] ↔ openAt w j.rows.length (demand n xs j) := by
  dsimp only
  rw [Tariff.activates]
  simp only [prices,Tariff.gain,fee,List.map_singleton,List.sum_singleton,Tariff.credit,
    Tariff.localFee,charge,Nat.one_mul,openAt]
  omega

theorem interval {a b c d lo q hi : Nat} (first : a+b*lo < c+d*lo)
    (last : a+b*hi < c+d*hi) (l : lo ≤ q) (h : q ≤ hi) : a+b*q < c+d*q := by
  by_cases order : b ≤ d
  · have bound := Nat.mul_le_mul_right (q-lo) order
    rw [Nat.mul_sub,Nat.mul_sub] at bound
    have := Nat.mul_le_mul_left b l
    have := Nat.mul_le_mul_left d l
    omega
  · have bound := Nat.mul_le_mul_right (hi-q) (Nat.le_of_not_ge order)
    rw [Nat.mul_sub,Nat.mul_sub] at bound
    have := Nat.mul_le_mul_left b h
    have := Nat.mul_le_mul_left d h
    omega

theorem connected {w t lo q hi : Nat} (a : openAt w t lo) (b : openAt w t hi)
    (l : lo ≤ q) (h : q ≤ hi) : openAt w t q := by
  unfold openAt at *
  have left := interval (a := w) (b := t) (c := 0) (d := w*t) (by omega) (by omega) l h
  have right := interval (a := w) (b := t) (c := 4*t) (d := w) (by omega) (by omega) l h
  omega

theorem lower {w t q : Nat} (hits : 0 < w) :
    w+t*q < w*t*q ↔ w < (w-1)*t*q := by
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right t hits
  have := Nat.mul_le_mul_right q (show t ≤ w*t by omega)
  omega

theorem upper {w t q : Nat} (many : w < t) :
    w+t*q < 4*t+w*q ↔ w+(t-w)*q < 4*t := by
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right q many
  omega

theorem band {w t q : Nat} (live : 0 < w) (many : w < t) :
    openAt w t q ↔ w < (w-1)*t*q ∧ w+(t-w)*q < 4*t := by
  rw [← lower live,← upper many,openAt];omega

theorem persists {w t q r : Nat} (few : t ≤ w) (onNow : openAt w t q) (later : q ≤ r) :
    openAt w t r := by
  have pos : 0 < w := by
    by_cases z : w = 0
    · simp [z,openAt] at onNow
    omega
  have first : w < (w-1)*t*q := (lower pos).mp (by unfold openAt at onNow;omega)
  have more := (lower pos).mpr (Nat.lt_of_lt_of_le first (Nat.mul_le_mul_left _ later))
  have bound := Nat.mul_le_mul_right (r-q) few
  rw [Nat.mul_sub,Nat.mul_sub] at bound
  have := Nat.mul_le_mul_left t later
  have := Nat.mul_le_mul_left w later
  unfold openAt at *
  omega

theorem turnover (q : Nat) : openAt 2 3 q ↔ 1 ≤ q ∧ q ≤ 9 := by
  unfold openAt
  omega

end Pricing

end RCompress.Shared.Search.Share
