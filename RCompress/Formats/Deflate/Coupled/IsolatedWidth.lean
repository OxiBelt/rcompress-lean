import RCompress.Formats.Deflate.Coupled.UnitGap

import RCompress.Spec.HeaderSplit

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire Describe
variable {p : Prices} {rs : List Run} {xs : List Nat} {i j : Nat} {prev : Option Nat}

theorem zeros (path : Plan p prev (List.replicate i 0 ++ 1::xs) rs)
    (fresh : prev ≠ some 1) :
    ∃ left right, rs = left++right ∧ Plan p prev (List.replicate i 0) left ∧
      Plan p (some 0) (1::xs) right := by
  cases i with
  | zero =>
    change Plan p prev (1::xs) rs at path
    exact ⟨[],rs,rfl,.empty _,path.changed fresh⟩
  | succ i => exact path.split (Nat.succ_pos i) (by simp)

theorem unit (path : Plan p (some 0) (1::xs) rs) :
    ∃ right, rs = ⟨1,0⟩ :: right ∧ 0 < p 1 ∧ Plan p (some 1) xs right := by
  obtain ⟨r,tail,rest,rfl,ok,eq,shape,later⟩ := path.start
  have symbol : r.symbol = 1 := by
    simp [Run.value] at eq
    split at eq <;> omega
  have extra := ok.2.2
  rw [symbol] at extra
  have price := ok.1
  rw [symbol] at price
  have amount : r.count = 1 := by simp [Run.count,symbol]
  simp [amount] at shape
  subst xs
  refine ⟨rest,?_,price,later⟩
  change r.extra < 1 at extra
  have low : r.extra = 0 := by omega
  cases r
  simp_all

theorem split (gap : 0 < j) (path : Plan p none
    (List.replicate i 0 ++ 1::(List.replicate j 0 ++ 1::xs)) rs) :
    ∃ left mid tail, Plan p none (List.replicate i 0) left ∧
      Plan p (some 1) (List.replicate j 0) mid ∧ Plan p (some 1) xs tail ∧
      0 < p 1 ∧ cost p rs = cost p left + cost p mid + 2*p 1 + cost p tail := by
  obtain ⟨left,a,rfl,before,first⟩ := zeros path (by decide)
  obtain ⟨b,rfl,live,more⟩ := unit first
  obtain ⟨mid,c,rfl,between,next⟩ := more.split gap (by simp)
  obtain ⟨tail,rfl,_,after⟩ := unit next
  refine ⟨left,mid,tail,before,between,after,live,?_⟩
  have one : Describe.charge p ⟨1,0⟩ = p 1 := rfl
  rw [cost_append,cost_cons,cost_append,cost_cons,one]
  omega

end RCompress.Deflate.Coupled
