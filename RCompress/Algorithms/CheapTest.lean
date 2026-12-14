import RCompress.Algorithms.ProbeTwelve

namespace RCompress.Deflate.Screen
open LZ

theorem coarse (t : Token) :
    7 ≤ fee false t ∧ fee false t ≤ 10 ∧
    10*fee true t ≤ 11*fee false t ∧
    (if isLit t then fee false t ≤ 8 else fee false t = 10) := by
  cases t with
  | lit x =>
    have := x.toNat_lt
    simp only [fee,isLit,↓reduceIte,symbolWidth]
    repeat' first | omega | split
  | copy d n => simp [fee,isLit];split <;> omega

theorem indicator (ts : List Token) :
    7*ts.length ≤ total false ts ∧ total false ts ≤ 10*ts.length ∧
    10*total true ts ≤ 11*total false ts ∧
    (if ts.any isLit then total false ts + 2 ≤ 10*ts.length
      else total false ts = 10*ts.length) := by
  induction ts with
  | nil => simp [total]
  | cons x xs ih =>
    have h := coarse x
    simp only [total,List.map_cons,List.length_cons,List.sum_cons,List.any_cons] at ih ⊢
    cases l : isLit x <;> cases r : xs.any isLit <;> simp [l,r] at h ih ⊢ <;> omega

def check (n bill f : Nat) :=
  (n ≤ 9 && bill ≤ 88) || bill ≤ 80+f%8

theorem simplified (pos : Nat) (ts : List Token) :
    test pos ts = check ts.length (total false ts) (pos+fixedBits ts+7) := by
  have h := indicator ts
  apply Bool.eq_iff_iff.mpr
  simp only [test,check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold credit
  have simple : total false ts ≤ 80+(pos+fixedBits ts+7)%8 ↔
      max (total false ts) (total true ts-8) ≤ 80+(pos+fixedBits ts+7)%8 := by
    constructor
    · intro le
      have : total true ts ≤ total false ts+8 := by omega
      omega
    · omega
  rw [← simple]
  cases flag : ts.any isLit <;> simp [flag] at h ⊢ <;> omega

theorem hits (pos : Nat) (ts : List Token)
    (tiny : ts.length ≤ 8 ∨ (ts.length ≤ 9 ∧ ts.any isLit) ∨ credit ts ≤ 80) :
    probe pos ts := by
  simp only [bounded,test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases tiny with a|a|a
  · exact .inr (Nat.le_trans (short a) (Nat.le_add_right ..))
  · exact .inl a
  · exact .inr (Nat.le_trans a (Nat.le_add_right ..))

theorem lookahead (pos : Nat) (xs ys : List Token) (len : xs.length = ys.length)
    (agree : xs.take 12 = ys.take 12) : probe pos xs = probe pos ys := by
  by_cases le : xs.length ≤ 12
  · rw [List.take_of_length_le le,List.take_of_length_le (show ys.length ≤ 12 by omega)] at agree
    rw [agree]
  · have miss (ts : List Token) (large : ¬ts.length ≤ 12) : (ts.drop 12).isEmpty = false := by
      simpa using large
    simp only [probe,miss xs le,miss ys (by omega),Bool.false_and]

def repeated := List.replicate 11 (Token.lit 0)
def highTail := repeated++[Token.copy 9 3]
def lowTail := repeated++[Token.lit 0]

theorem last_matters :
    highTail.length = lowTail.length ∧ highTail.take 11 = lowTail.take 11 ∧
    probe 0 highTail = true ∧ probe 0 lowTail = false ∧
    LZ.decode limits [] highTail = some (List.replicate 14 0) ∧
    LZ.decode limits [] lowTail = some (List.replicate 12 0) := by decide +kernel

end RCompress.Deflate.Screen
