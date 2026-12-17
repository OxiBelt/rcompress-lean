import RCompress.Formats.Shared.Search.Share.ActivationInterval

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

/-- The benefit for one class before paying the common setup. -/
def advantage (w t q : Nat) := min (w*t*q) (4*t + w*q) - t*q

theorem isolated (w t q : Nat) : openAt w t q ↔ w < advantage w t q := by
  unfold openAt advantage
  omega

theorem normalForm {w : Nat} (positive : 0 < w) (t q : Nat) :
    advantage w t q = min ((w-1)*t*q) (4*t+w*q-t*q) := by
  rw [advantage,Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right t positive
  have := Nat.mul_le_mul_right q (show t ≤ w*t by omega)
  omega

theorem decreasing {w t q r : Nat} (ordered : w ≤ t) (step : q ≤ r) :
    4*t + w*r - t*r ≤ 4*t + w*q - t*q := by
  have bound := Nat.mul_le_mul_right (r-q) ordered
  rw [Nat.mul_sub,Nat.mul_sub] at bound
  have := Nat.mul_le_mul_left t step
  have := Nat.mul_le_mul_left w step
  omega

theorem abundant {w t q : Nat} (fewer : t ≤ w) (positive : 0 < t) (hit : 0 < q) :
    w < 4*t + w*q - t*q := by
  have sufficient := Nat.mul_le_mul_left (w-t) hit
  rw [Nat.mul_one,Nat.sub_mul] at sufficient
  have h := Nat.mul_le_mul_right q fewer
  omega

/-- Below setup, a rising credit cannot come from the posting term. -/
theorem scanTerm {w t q r : Nat} (step : q ≤ r) (hit : 0 < q)
    (low : advantage w t q ≤ w) (rise : advantage w t q < advantage w t r) :
    2 ≤ w ∧ 0 < t ∧ advantage w t q = (w-1)*t*q := by
  have lw : 2 ≤ w := by
    by_cases z : w = 0
    · simp [z,advantage] at rise
    by_cases o : w = 1
    · simp [o,advantage] at rise;omega
    omega
  have lt : 0 < t := by
    by_cases z : t = 0
    · simp [z,advantage] at rise
    omega
  refine ⟨lw,lt,?_⟩
  have u := normalForm (by omega : 0 < w) t q
  have v := normalForm (by omega : 0 < w) t r
  by_cases order : w ≤ t
  · have := decreasing order step
    omega
  · have := abundant (Nat.le_of_not_ge order) lt hit
    omega

end Pricing

end RCompress.Shared.Search.Share
