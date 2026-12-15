import RCompress.Algorithms.CurvePacking

namespace RCompress.Deflate.Describe.Number.Cache
open Stair.Bands

theorem recover_series {x : Nat} (cap : x < offset 27) :
    (unpackSeries x).Fits ∧ (unpackSeries x).index = x := by
  let t := Stair.Bands.select x 26
  let k := x-offset t
  obtain ⟨le,lo,hi⟩ := Stair.Bands.limits 26 cap
  change t ≤ 26 at le
  change offset t ≤ x at lo
  change x < offset (t+1) at hi
  rw [offset.eq_2] at hi
  have bound : k < starts t * stride t := by
    unfold k;unfold Stair.Bands.size at hi;omega
  have pos : 0 < stride t := Stair.positive _ _
  have high := (Nat.div_lt_iff_lt_mul pos).mpr bound
  obtain ⟨sorted,len,inv⟩ :=
    Stair.inverse (n := t) (d := 5) (Nat.mod_lt k pos)
  change Series.Fits ⟨8*t+k/stride t,t,Stair.decode t 5 (k%stride t)⟩ ∧ _
  constructor
  · unfold starts at high
    exact ⟨le,Nat.le_add_right ..,by dsimp;omega,len,sorted⟩
  · change offset t + (Stair.rank (Stair.decode t 5 (k%stride t)) +
      stride t*(8*t+k/stride t-8*t)) = x
    change Stair.rank (Stair.decode t 5 (k%stride t)) = k%stride t at inv
    rw [inv,Nat.add_sub_cancel_left,Nat.mod_add_div]
    exact Nat.add_sub_of_le lo

def optionCode (p : Option Nat) := (p.map (·+1)).getD 0

def optionValue : Nat → Option Nat
  | 0 => none
  | n+1 => some n

theorem option_eq (p : Option Nat) : optionValue (optionCode p) = p := by cases p <;> rfl

theorem option_inv (n : Nat) : optionCode (optionValue n) = n := by cases n <;> rfl

def Summary.index (v : Summary) :=
  optionCode v.disabled + 2228*optionCode (v.live.map Series.index)

def recover (n : Nat) : Summary :=
  ⟨optionValue (n%2228),(optionValue (n/2228)).map unpackSeries⟩

attribute [local irreducible] Stair.Bands.offset

def count := (offset 27 + 1) * 2228

theorem size : count = 1031706843764 ∧ 2^39 < count ∧ count ≤ 2^40 := by
  decide +kernel

variable {v : Summary}

theorem components (ok : v.Fits) :
    optionCode v.disabled < 2228 ∧ optionCode (v.live.map Series.index) < offset 27 + 1 := by
  constructor
  · cases h : v.disabled with
    | none => decide
    | some a =>
      have := ok.1 a h
      change a+1 < 2228;omega
  · cases h : v.live with
    | none => exact Nat.succ_pos _
    | some s => exact Nat.succ_lt_succ (Series.bound (ok.2 _ h))

private theorem pair_lt {x y a b : Nat} (left : x < a) (right : y < b) : x+a*y < b*a := by
  have pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) left
  rw [← Nat.div_lt_iff_lt_mul pos,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt left,Nat.zero_add]
  exact right

theorem bound (ok : v.Fits) : v.index < count :=
  pair_lt (components ok).1 (components ok).2

theorem back (ok : v.Fits) : recover v.index = v := by
  have low := (components ok).1
  rw [recover,Summary.index,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt low,Nat.zero_add,option_eq,option_eq]
  have same : (v.live.map Series.index).map unpackSeries = v.live := by
    cases h : v.live with
    | none => rfl
    | some s => exact congrArg some (Series.back (ok.2 s h))
  rw [same]

end RCompress.Deflate.Describe.Number.Cache
