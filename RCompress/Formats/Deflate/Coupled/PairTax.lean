import RCompress.Formats.Deflate.Coupled.PairCounts
import RCompress.Cost.FloorCosts

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

open RCompress.Deflate.Dynamic.Floor

/-- Extra cost for three used leaves each occurring at least twice. -/
theorem reserveFour {d l z a b c x y w : Nat}
    (kraft : a+b+c ≤ 128) (f : Rent d a x) (g : Rent l b y) (h : Rent z c w)
    (hd : 2 ≤ d) (hl : 2 ≤ l) (hz : 2 ≤ z) : 4 ≤ x+y+w := by
  unfold Rent at *
  omega

def pricesFor (r l z : Nat) : Totals := ⟨2,r,l,z⟩

theorem stronger {p : Prices} {r l z : Nat}
    (fit : p.fits) (live : (pricesFor r l z).live p) (two : 2 ≤ l) (both : 2 ≤ z) :
    2+3*r+8*l+z+4 ≤ (pricesFor r l z).bill p := by
  obtain ⟨e,a⟩ := Floor.account live.1
  obtain ⟨f,_⟩ := Floor.account live.2.1
  obtain ⟨g,b⟩ := Floor.account live.2.2.1
  obtain ⟨h,c⟩ := Floor.account live.2.2.2
  have cap : area p.pos + area p.rep + area p.big + area p.small ≤ 128 := fit
  have bound := reserveFour (by omega) (a (by simp [pricesFor])) (b (Nat.lt_of_succ_lt two))
    (c (Nat.lt_of_succ_lt both)) (by simp [pricesFor]) two both
  rw [Totals.bill,Nat.mul_add,Nat.mul_add,e,f,g,h]
  simp only [pricesFor] at bound ⊢
  omega

theorem charges {p : Prices} {r l z : Nat} (fit : p.fits)
    (live : (pricesFor r l z).live p) (two : 2 ≤ l) :
    exposure 2 r l z ((pricesFor r l z).bill p) ∧
      (2 ≤ z → 2+3*r+8*l+z+4 ≤ (pricesFor r l z).bill p) :=
  ⟨premium fit live (Nat.le_refl _) (by simp [pricesFor]) two,stronger fit live two⟩

end RCompress.Deflate.Coupled.Pairs
