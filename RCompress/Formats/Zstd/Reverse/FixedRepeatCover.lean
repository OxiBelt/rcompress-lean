import RCompress.Formats.Zstd.Reverse.DemandDistinct

namespace RCompress.Zstd.Backward.Fixed

def free (v : Nat) : List (Option Nat) := [none,some v]
def fixed (v : Nat) : List (Option Nat) := [some v]

def product (k : Link) (xs ys zs : List (Option Nat)) :=
  xs.flatMap fun a => ys.flatMap fun b => zs.map fun c => (Cube.mk a b c,k)

def candidates (n : Nat) (r : Repeats) :=
  product .same (free r.first) (free r.second) (free r.third) ++
    (if n = 0 then product .firstPair (fixed r.second) (free r.first) (free r.third)
     else product .firstPair (fixed r.first) (free r.second) (free r.third)) ++
    (if n = 0 then product .lastPair (free r.first) (fixed r.third) (free r.second)
     else product .lastPair (free r.first) (fixed r.second) (free r.third)) ++
    (if n = 0 then
       if 1 < r.first then product .minus (free r.first) (free r.second) (fixed (r.first-1))
       else []
     else product .minus (free r.first) (free r.second) (fixed r.third))

theorem size (n : Nat) (r : Repeats) :
    (candidates n r).length = if n = 0 ∧ r.first ≤ 1 then 16 else 20 := by
  unfold candidates
  by_cases h : n = 0 <;> by_cases e : 1 < r.first <;>
    simp [h,e,show r.first ≤ 1 ↔ ¬1 < r.first by omega,product,free,fixed]

theorem row {x : Cube} {k j : Link} {a b c : List (Option Nat)} :
    (x,k) ∈ product j a b c ↔ k = j ∧ x.first ∈ a ∧ x.second ∈ b ∧ x.third ∈ c := by
  cases x
  simp [product]
  grind

theorem included {x : Cube} {k : Link} {r : Repeats} {n : Nat} (allowed : Kinded x k)
    (ok : (expand (some (x,k))).Holds n r) : (x,k) ∈ candidates n r := by
  obtain ⟨a,b,c⟩ := x
  by_cases empty : n = 0
  · subst n
    cases k <;> simp [candidates,row,expand,Boundary.Holds,Boundary.field,derive,accepts,
      Cube.Holds,Kinded] at ok allowed ⊢
    all_goals cases c <;> simp [free,fixed,fits] at * <;> grind
  · cases k <;> simp [candidates,row,expand,Boundary.Holds,Boundary.field,empty,accepts,
      Cube.Holds,Kinded] at ok allowed ⊢
    all_goals simp [free,fixed,fits] at * <;> grind

end RCompress.Zstd.Backward.Fixed
