import RCompress.Cost.MixCost
import RCompress.Cost.WidthFloor

namespace RCompress.Deflate.Screen
open RCompress.Deflate.Dynamic Describe PrefixCode

theorem extra {s : Mix} (live : Rich s) (two : 2 ≤ s.long) (x : Nat) :
    8*s.long+8 ≤ s.fee x ∧ (26 ≤ s.width → 8*s.long+16 ≤ s.fee x) := by
  have a : x = 0 ∨ x = 1 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨
      (0 ≠ x ∧ 1 ≠ x ∧ 16 ≠ x ∧ 17 ≠ x ∧ 18 ≠ x) := by omega
  unfold Rich at live
  rcases a with rfl|rfl|rfl|rfl|rfl|⟨a,b,c,d,e⟩
  all_goals simp_all [Mix.fee,Mix.width,flat]
  all_goals omega

theorem actualBig {p : Prices} {prev : Option Nat} {xs : List Nat} {rs : List Run}
    (ok : Plan p prev xs rs) (live : 0 < (samples rs).long) : 0 < p 18 := by
  induction ok with
  | empty => contradiction
  | @step _ r _ rs first _ ih =>
    by_cases yes : r.symbol = 18
    · rw [← yes];exact first.1
    have lt := first.2.1.1
    have clear : (tally r.symbol).long = 0 := by
      unfold tally
      repeat' first | rfl | omega | split
    simp only [samples,Mix.plus,clear,Nat.zero_add] at live
    exact ih live

variable {m : Metadata} {xs : List Nat} {bs : Wire.Bits}

theorem work (path : Widths m.alphabet none xs bs)
    (one : 2 ≤ xs.countP unit) (other : 2 ≤ xs.countP deeper)
    (d : Nat) (low : 2 ≤ d) (high : d < 16) (on : 0 < prices m d)
    (live : 0 < prices m 1) (stop : 0 < width xs 256) :
    24 ≤ bs.length ∧ (282 ≤ xs.length → 32 ≤ bs.length) := by
  by_cases short : bs.length < 32
  · obtain ⟨rs,plan,rfl⟩ := Describe.decode (correspond m) path
    rw [(plan.encode (correspond m)).2] at short ⊢
    obtain ⟨l,v,sum,early,late⟩ := cut plan stop
    have lhs : 2 ≤ l := by omega
    have seen := actualBig plan (by omega)
    obtain ⟨x,key⟩ := allowedPrice low high live on seen
    have bound := budget plan key
    have shape := rich plan one other
    have := extra shape (by omega) x
    omega
  · omega

end RCompress.Deflate.Screen
