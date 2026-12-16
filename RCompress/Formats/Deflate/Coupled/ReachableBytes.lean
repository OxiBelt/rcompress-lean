import RCompress.Formats.Deflate.Coupled.SparseCatalogue
import RCompress.Formats.Deflate.Coupled.LateLiteral
import RCompress.Formats.Deflate.Coupled.BudgetBand

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

def menu := [model 0,model 1,model 2,model 3,model 4,wider]

def pick (x : UInt8) : Model :=
  if x.toNat < 103 then model 0 else if x.toNat < 118 then model 1
  else if x.toNat < 133 then model 2 else if x.toNat < 148 then model 3
  else if x.toNat < 241 then model 4 else wider

theorem member (x : UInt8) : pick x ∈ menu := by
  unfold pick menu
  repeat' first | split | simp

private theorem good {i : Slot} {x : UInt8} {n : Nat} (atN : start i = n)
    (lo : n ≤ x.toNat) (hi : x.toNat < n+15) :
    Carries (model i) x ∧ (model i).bitCount [.lit x] ≤ 96 := by
  subst n
  exact ⟨(atSlot lo hi).1,Nat.le_of_eq (atSlot lo hi).2⟩

theorem selected {x : UInt8} (ok : Region x.toNat) :
    Carries (pick x) x ∧ (pick x).bitCount [.lit x] ≤ 96 := by
  unfold pick
  unfold Region at ok
  split
  · exact good (n := 0) rfl (by omega) (by omega)
  split
  · exact good (n := 103) rfl (by omega) (by omega)
  split
  · exact good (n := 118) rfl (by omega) (by omega)
  split
  · exact good (n := 133) rfl (by omega) (by omega)
  split
  · exact good (n := 138) rfl (by omega) (by omega)
  · obtain ⟨on,eq⟩ := wide_price (x := x) (by omega)
    exact ⟨on,by omega⟩

theorem twelve (x : UInt8) :
    (∃ b v n, Single x b v n ∧ v.length ≤ 12) ↔ Region x.toNat := by
  constructor
  · rintro ⟨b,v,n,wire,len⟩
    by_cases ok : Region x.toNat
    · exact ok
    have := (excludes wire ok).2
    omega
  · intro yes
    obtain ⟨live,size⟩ := selected yes
    have ok := Coupled.realize live
    exact ⟨_,_,_,ok,by have := (unique ok).2.2;omega⟩

end RCompress.Deflate.Coupled.Band
