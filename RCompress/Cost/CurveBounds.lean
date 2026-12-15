import RCompress.Spec.LongPrices

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

variable {r s d n l x y : Nat} {c : Counts}

theorem available (r s d : Nat) (length : 11 ≤ n) (live : 0 < l) (limit : l ≤ 7) :
    ∃ x, ask r s d n l = some x := by
  have start : Range (repeated r s l d) 0 n := ⟨rfl,live,length⟩
  obtain ⟨v,hit,_⟩ := minimum (p := repeated r s l d) limit (pure_valid start false)
  rw [ask,Cut.rate_eq,rate,hit]
  exact ⟨_,rfl⟩

theorem long_upper (length : 11 ≤ n) (live : 0 < l) (best : Least r s d n l x) :
    x ≤ height n*(l+7) := by
  have bound := best.2 (pureLong n) (pure_valid ⟨rfl,live,length⟩ false)
  rw [billAt,pure_cost] at bound
  exact bound

theorem active (length : 11 ≤ n) (live : 0 < l) (limit : l ≤ 7)
    (best : Least r s d n l x) (ok : permits r s d n l c)
    (hit : billAt r s d l c = x) : n/138 ≤ c.t := by
  apply Nat.le_of_not_gt
  intro earlier
  have low := before (p := repeated r s l d) ok limit earlier
  rw [pure_cost] at low
  have eq : height n*(l+7) < x := hit ▸ low
  exact Nat.not_lt_of_le (long_upper length live best) eq

theorem below (length : 11 ≤ n) (live : 0 < l) (limit : l ≤ 7)
    (low : Least r s d n l x) (top : Least r s d n 7 y) :
    x + n/138 * (7-l) ≤ y := by
  obtain ⟨v,ok,price⟩ := top.1
  have q := active length (by decide) (by decide) top ok price
  have lower := low.2 _ (change ok (Or.inl live))
  rw [← price,linear _ _ _ _ _ _ limit]
  exact Nat.add_le_add lower (Nat.mul_le_mul_right _ q)

theorem equality (length : 11 ≤ n) (live : 0 < l) (limit : l ≤ 7)
    (low : Least r s d n l x) (top : Least r s d n 7 y) :
    x = min (y - n/138 * (7-l)) (height n*(l+7)) := by
  have le := below length live limit low top
  have hi := long_upper length live low
  obtain ⟨c,ok,fee⟩ := low.1
  rcases bracket (p := repeated r s l d) ok limit with floor | full
  · have bound := top.2 _ (change ok (Or.inl (by decide)))
    rw [linear _ _ _ _ _ _ limit,fee,floor] at bound
    omega
  · rw [pure_cost] at full
    have bound : height n*(l+7) ≤ x := fee ▸ full
    omega

end RCompress.Deflate.Describe.Number.Cache
