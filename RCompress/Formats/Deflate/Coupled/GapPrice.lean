import RCompress.Formats.Deflate.Coupled.MissingSeed
import RCompress.Formats.Deflate.Coupled.PairCosts

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

open RCompress.Deflate.Dynamic.Floor

theorem projected {p : Prices} {i c d j k n : Nat} {s t : Totals}
    (l : Gap p i c s j) (r : Gap p (255-i) d t k)
    (inside : 0 < i ∧ i < 255)
    (h : Profile (s.repeats+t.repeats) (s.longs+t.longs) (s.zeros+t.zeros) (j+k) n) :
    cost i ≤ n := by
  by_cases high : 100 ≤ n
  · exact Nat.le_trans (maxCost i) high
  obtain ⟨floor,limit⟩ := h
  obtain ⟨two,same|other⟩ := limit (by omega)
  · obtain ⟨one,no,_,target⟩ := same
    have small := (seed l r inside.1 inside.2 two one no).2.2
    unfold cost
    repeat' first | omega | split
  · have q := slots l r two
    unfold cost
    repeat' first | omega | split

theorem restrictPrice {b : Learned.Model} {x : UInt8}
    (on : Carries b x) (body : usedBits b x = 2) :
    cost x.toNat ≤ b.bitCount [.lit x] := by
  have floor := (Coupled.minimum on).1
  by_cases outside : x.toNat = 0 ∨ x.toNat = 255
  · have small : slack x.toNat = 0 := by unfold slack edge;omega
    simpa [cost,small] using floor
  have hi : x.toNat < 255 := by have := x.toNat_lt;omega
  by_cases large : 100 ≤ b.bitCount [.lit x]
  · exact Nat.le_trans (maxCost _) large
  obtain ⟨m,ls,ms,lo,mid,active,minHeader⟩ := decomposition on body hi
  obtain ⟨s,j,l⟩ := gapCount lo (by decide)
  obtain ⟨t,k,r⟩ := gapCount mid (by decide)
  have sum := charged b x
  have h := affordable l r active (by omega) (Nat.lt_of_not_ge large)
  exact projected l r ⟨by omega,hi⟩ h

end RCompress.Deflate.Coupled.Pairs
