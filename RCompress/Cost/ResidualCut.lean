import RCompress.Algorithms.LongBracket

namespace RCompress.Deflate.Describe.Number

def Separate (p : Prices) := p 0 ≠ 1 ∨ p 17 ≠ 1

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem last (ok : Legal p 0 seed n c) (small : shortPrice p 0 c ≤ 13)
    (high : 138*c.t+30 < n) : p 0 = 1 ∧ p 17 = 1 := by
  have cap := ok.2.1
  unfold Counts.most at cap
  have paid := cheapest ok
  have three : c.s = 3 := by omega
  have digits : c.s = 3 ∧ c.d = 1 ∧ c.r = 0 := by omega
  have active := ok.2.2.2.2
  unfold shortPrice at small
  rw [digits.1,digits.2.1,digits.2.2,Nat.zero_mul,Nat.one_mul] at small
  omega

theorem residue (ok : Legal p w seed n c) (equal : c.t = n/138) (low : p 18 ≤ 7)
    (live : Range p w n)
    (cut : 32 ≤ n%138 ∨ (31 ≤ n%138 ∧ Separate p)) :
    bill p w (pureLong n) ≤ bill p w c := by
  have yes : 14 ≤ shortPrice p w c := by
    by_cases h : shortPrice p w c ≤ 13
    · rcases cut with high|⟨high,separate⟩
      · have := limit ok h;omega
      · obtain ⟨rfl,_,_⟩ := live
        have := last ok h (by omega)
        unfold Separate at separate;omega
    · omega
  rw [pure_cost,show height n = c.t+1 by unfold height;omega,Nat.succ_mul]
  change _ ≤ shortPrice p w c+c.t*(p 18+7)
  omega

theorem floor_price (ok : Legal p w seed n c) (same : c.t = n/138)
    (high : 5*(p 18+7) ≤ 2*(n%138)) :
    bill p w (pureLong n) ≤ bill p w c := by
  have := density ok
  rw [pure_cost,show height n = c.t+1 by unfold height;omega,Nat.succ_mul]
  change _ ≤ shortPrice p w c+c.t*(p 18+7)
  omega

end RCompress.Deflate.Describe.Number
