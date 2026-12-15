import RCompress.Cost.EndpointRuns

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

variable {r s d n l x : Nat}

theorem cold_bound (ok : Least r s d n l x) :
    x ≤ (ask r s d n 0).getD x := by
  cases h : ask r s d n 0 with
  | none => exact Nat.le_refl _
  | some y =>
    have law := (specification _ _ _ _ (Nat.zero_le 7)).mp h
    obtain ⟨c,live,fee⟩ := law.1
    have absent := none_used live (Or.inr rfl)
    rw [Option.getD_some,← fee,no_long (l := 0) (k := l) absent]
    exact ok.2 _ (change live (Or.inr absent))

theorem cold_cover (ok : Least r s d n l x) (low : 11 ≤ n) (high : n ≤ 138)
    (live : 0 < l) :
    x = min ((ask r s d n 0).getD (l+7)) (l+7) := by
  have pure := long_upper low live ok
  rw [show height n = 1 by unfold height;omega,Nat.one_mul] at pure
  refine Nat.le_antisymm (Nat.le_min.mpr ⟨?_,pure⟩) ?_
  · have bound := cold_bound ok
    cases h : ask r s d n 0 <;> rw [h] at bound <;> first | exact bound | exact pure
  · obtain ⟨c,valid,rfl⟩ := ok.1
    by_cases used : c.t = 0
    · have pay : permits r s d n 0 c := change valid (Or.inr used)
      obtain ⟨z,result,le⟩ := minimum (p := repeated r s 0 d) (Nat.zero_le 7) pay
      apply Nat.le_trans (Nat.min_le_left ..)
      rw [ask,Cut.rate_eq,rate,result,Option.map_some,Option.getD_some,no_long (k := 0) used]
      exact le
    · have high := Nat.mul_le_mul_right (l+7) (show 1 ≤ c.t by omega)
      apply Nat.le_trans (Nat.min_le_right ..)
      change _ ≤ shortPrice (repeated r s l d) 0 c + c.t*(l+7)
      omega

theorem from_cold (r s d : Nat) (low : 11 ≤ n) (high : n ≤ 138) :
    ask r s d n 7 = some (min ((ask r s d n 0).getD 14) 14) := by
  obtain ⟨x,hit⟩ := available r s d low (by decide : 0 < 7) (by decide)
  rw [hit]
  exact congrArg some (cold_cover ((specification _ _ _ _ (Nat.le_refl 7)).mp hit) low high (by decide))

end RCompress.Deflate.Describe.Number.Cache
