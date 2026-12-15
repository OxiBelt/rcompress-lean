import RCompress.Cost.FixedLong

namespace RCompress.Deflate.Describe.Number

def shortPrice (p : Prices) (w : Nat) (c : Counts) :=
  c.d*p w + c.r*(p 16+2) + c.s*(p 17+3)

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem at_least {k unit : Nat} (enabled : k = 0 ∨ 0 < unit) :
    k ≤ k * unit := by
  rcases enabled with rfl|ok
  · exact Nat.zero_le _
  · exact Nat.le_mul_of_pos_right _ ok

theorem cheapest (ok : Legal p w seed n c) :
    c.d + 3*c.r + 4*c.s ≤ shortPrice p w c := by
  obtain ⟨_,_,_,_,d,r,s,_⟩ := ok
  have := at_least d
  have := at_least r
  have := at_least s
  unfold shortPrice;rw [Nat.mul_add,Nat.mul_add]
  omega

theorem density (ok : Legal p w seed n c) : 2*n ≤ 5*shortPrice p w c + 276*c.t := by
  have := cheapest ok
  have := ok.2.1
  unfold Counts.most at *
  omega

theorem limit (ok : Legal p w seed n c) (small : shortPrice p w c ≤ 13) :
    n ≤ 138*c.t + 31 := by
  have cap := ok.2.1
  unfold Counts.most at cap
  have paid := cheapest ok
  by_cases three : c.s = 3
  · omega
  · have high : c.s ≤ 2 := by omega
    omega

end RCompress.Deflate.Describe.Number
