import RCompress.Cost.FloorRent

namespace RCompress.Deflate.Dynamic.Floor
open PrefixCode

def exposure (d r l z c : Nat) :=
  let b := d + 3*r + 8*l + z
  b ≤ c ∧
  (0 < r → b+2 ≤ c) ∧
  (0 < r → 2 ≤ d → b+3 ≤ c) ∧
  (0 < z → b+2 ≤ c) ∧
  (0 < z → 2 ≤ d → b+3 ≤ c) ∧
  (0 < r → 0 < z → b+min (d+r+l+z)
    (min (r+l+z+2) (min (d+l+z+2) (min (d+r+z+2) (d+r+l+2)))) ≤ c)

theorem bound {d r l z c k b : Nat} (first : 0 < d) (two : 2 ≤ l)
    (base : k ≤ d+6*r)
    (condition : 2*k ≤ d+6*r ∨ 0 < z ∨ 3 ≤ l) (exp : exposure d r l z c)
    (t : k = 4 ∧ b = 24 ∨ k = 8 ∧ b = 28 ∨ k = 16 ∧ b = 33 ∨ k = 32 ∧ b = 40) :
    b ≤ c := by
  unfold exposure at exp
  omega

theorem premium {p : Prices} {s : Totals} {cost : Nat}
    (fit : p.fits) (live : s.live p) (price : s.bill p ≤ cost)
    (first : 0 < s.direct) (long : 2 ≤ s.longs) :
    exposure s.direct s.repeats s.longs s.zeros cost := by
  obtain ⟨a,ar⟩ := account live.1
  obtain ⟨b,br⟩ := account live.2.1
  obtain ⟨c,cr⟩ := account live.2.2.1
  obtain ⟨e,er⟩ := account live.2.2.2
  have enough : area p.pos + area p.rep + area p.big + area p.small ≤ 128 := fit
  have ap := ar first
  have cp := cr (by omega)
  rw [Totals.bill,Nat.mul_add,Nat.mul_add,a,b,c,e] at price
  have zero (seen : 0 < s.zeros) := three (by omega) ap (er seen) cp first seen (by omega)
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · intro r
    have := (three (by omega) ap (br r) cp first r (by omega)).1;omega
  · intro r big
    have := (three (by omega) ap (br r) cp first r (by omega)).2 big long;omega
  · intro z
    have := (zero z).1;omega
  · intro z big
    have := (zero z).2 big long;omega
  · intro r z
    have := four enough ap (br r) cp (er z);omega

end RCompress.Deflate.Dynamic.Floor
