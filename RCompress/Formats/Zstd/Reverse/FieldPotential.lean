import RCompress.Formats.Zstd.Reverse.OffsetPreimage

namespace RCompress.Zstd.Backward.Cost
open LZ

def bit (x : Option Nat) := if x.isSome then 1 else 0

def slots (z : Cube) := bit z.first+bit z.second+bit z.third

def weight : Need → Nat
  | none => 0
  | some q => slots q

def load (z : Packed) := weight (expand z).afterLiteral

def request : Token → Nat
  | .lit _ => 0
  | .copy .. => 1

def copies (xs : List Tagged) := (xs.map fun x => request x.1).sum

theorem fresh (z : Packed) : weight (expand z).fresh ≤ load z := by
  cases z with
  | none => exact Nat.le_refl _
  | some x =>
    obtain ⟨q,k⟩ := x
    change weight (derive q k) ≤ slots q
    cases k with
    | same => exact Nat.le_refl _
    | firstPair | lastPair => simp only [derive,weight,slots];omega
    | minus =>
      cases h : q.third with
      | none => simp [derive,h,weight]
      | some d =>
        by_cases ok : 0 < d ∧ fits q.first (d+1)
        · simp [derive,h,ok,weight,slots,bit];omega
        · simp [derive,h,ok,weight]

theorem preimage (q : Need) (d v : Nat) :
    weight (pull 1 d v q) ≤ weight q + (if v ≤ 3 then 1 else 0) := by
  cases q with
  | none => cases h : select 1 d v <;> simp [pull,h,weight]
  | some q =>
    by_cases ok : fits q.first d
    · by_cases a : v = 1
      · subst v;simp [pull,select,Move.pull,ok,weight,slots,bit];omega
      by_cases b : v = 2
      · subst v;simp [pull,select,Move.pull,ok,weight,slots,bit];omega
      by_cases c : v = 3
      · subst v;simp [pull,select,Move.pull,ok,weight,slots,bit]
      by_cases e : v = d+3
      · have pos : 0 < d := by omega
        have hit : select 1 d v = some .push := by
          rw [select,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_left e]
        simp only [pull,hit,Option.bind_eq_bind,Option.bind_some]
        simp [Move.pull,ok,pos,weight,slots,bit];omega
      · simp [pull,select,a,b,c,e,weight]
    · cases h : select 1 d v <;> simp [pull,h,Move.pull,ok,weight]

theorem literal (b : UInt8) (v : Nat) (s : Packed) :
    load (advance (.lit b) v s) ≤ load s := by
  rw [load,advances,Boundary.prepend]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem one (d n v : Nat) (s : Packed) :
    load (advance (.copy d n) v s) ≤ load s + (if v ≤ 3 then 1 else 0) := by
  rw [load,advances,Boundary.prepend]
  exact Nat.le_trans (preimage _ _ _) (Nat.add_le_add_right (fresh s) _)

theorem bound (xs : List Tagged) : load (compile xs) ≤ copies xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨t,v⟩ := x
    rw [copies,List.map_cons,List.sum_cons,← copies,compile]
    cases t with
    | lit b => rw [request,Nat.zero_add];exact Nat.le_trans (literal ..) ih
    | copy d n =>
      have := one d n v (compile xs)
      rw [request]
      split at this <;> omega

end RCompress.Zstd.Backward.Cost
