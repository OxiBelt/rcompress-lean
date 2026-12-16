import RCompress.Formats.Deflate.Coupled.PairTax

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

open RCompress.Deflate.Dynamic.Floor

def Profile (r l z j total : Nat) :=
  92 ≤ total ∧ (total < 100 → l = 2 ∧
    ((r = 1 ∧ z = 0 ∧ j = 0 ∧ 98 ≤ total) ∨
    (r = 0 ∧ z+9*j ≤ 10 ∧ (total < 99 → z+9*j ≤ 2) ∧
      (total < 98 → z+9*j ≤ 1) ∧ (total < 96 → z+9*j = 0))))

theorem profile {r l z j total : Nat} {p : Prices} (fit : p.fits)
    (live : (pricesFor r l z).live p) (two : 2 ≤ l) (short : j ≤ z)
    (price : 74+(pricesFor r l z).bill p+3*j ≤ total) : Profile r l z j total := by
  obtain ⟨fee,special⟩ := charges fit live two
  unfold Profile
  unfold exposure at fee
  omega

variable {a b c d j k : Nat} {s t : Totals} {p : Prices}

def combined (s t : Totals) :=
  pricesFor (s.repeats+t.repeats) (s.longs+t.longs) (s.zeros+t.zeros)

theorem paidBoth (left : Gap p a c s j) (right : Gap p b d t k) (pos : 0 < p.pos) :
    (combined s t).live p ∧ (combined s t).bill p + 3*(j+k) ≤ c+d+2*p.pos := by
  have l := left.live
  have r := right.live
  have x := left.paid
  have y := right.paid
  simp only [combined,pricesFor,Totals.live,Totals.bill,Nat.add_mul,left.noSeed,
    right.noSeed,Nat.zero_mul] at l r x y ⊢
  omega

theorem affordable {x : UInt8} {m : Metadata} {c d j k total : Nat}
    (left : Gap (Floor.prices m) x.toNat c s j)
    (right : Gap (Floor.prices m) (255-x.toNat) d t k)
    (on : 0 < Describe.prices m 1)
    (bill : 74+c+d+2*Describe.prices m 1 ≤ total) (small : total < 100) :
    Profile (s.repeats+t.repeats) (s.longs+t.longs) (s.zeros+t.zeros) (j+k) total := by
  have best : 0 < (Floor.prices m).pos ∧ (Floor.prices m).pos ≤ Describe.prices m 1 := by
    simp only [Floor.prices,Floor.leaf]
    have enabled : m.alphabet.active 1 := on
    exact Floor.shortest (m := m) (i := 1) (js := choices) ((domain 1).mpr (by decide)) enabled
  obtain ⟨active,price⟩ := paidBoth left right best.1
  have long : 2 ≤ s.longs+t.longs := by
    have x1 := left.capacity
    have x2 := right.capacity
    omega
  apply profile (capacity m) active long (Nat.add_le_add left.short right.short)
  unfold combined at price
  omega

end RCompress.Deflate.Coupled.Pairs
