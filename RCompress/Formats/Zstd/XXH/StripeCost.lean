import RCompress.Cost.PinFront
import RCompress.Formats.Zstd.XXH.StripeTail

namespace RCompress.Zstd.XXH.Periodic
open LZ.Exchange PhaseCache

def issued (m : Nat) :=
  (List.range m).flatMap fun i => List.range' (4*i) 4

def demand (n : Nat) :=
  issued (n/32) ++ List.range' (4*(n/32)) ((n%32)/8)

theorem issued_eq (m : Nat) : issued m = List.range' 0 (4*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [issued,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      ← issued,ih,Nat.mul_succ]
    simpa only [Nat.zero_add] using
      (List.range'_append_1 (s := 0) (m := 4*m) (n := 4))

theorem demand_eq (n : Nat) : demand n = List.range (n/8) := by
  rw [demand,issued_eq,List.range_eq_range']
  simpa only [Nat.zero_add,show 4*(n/32)+n%32/8 = n/8 by omega] using
    (List.range'_append_1 (s := 0) (m := 4*(n/32)) (n := n%32/8))

def sourceBytes (a : Array UInt8) (d n pins : Nat) :=
  let t := table a d pins
  8*(t.size+(demand n).countP fun i => t[i%quota d 8]?.isNone) + n%8

def budget (d n k : Nat) := reserve (quota d 8) k (n/8)

variable {d : Nat}

theorem bypass (a : Array UInt8) (d pins i : Nat) :
    (table a d pins)[i%quota d 8]?.isNone = !retained (quota d 8) pins i := by
  by_cases h : i%quota d 8 < pins
  · rw [Array.getElem?_eq_getElem (by rwa [slots])]
    simp [retained,h]
  · rw [Array.getElem?_eq_none (by rw [slots];omega)]
    simp [retained,h]

theorem charge (a : Array UInt8) (d n k : Nat) :
    sourceBytes a d n k = 8*loads (quota d 8) k (n/8) + n%8 := by
  simp only [sourceBytes,slots,demand_eq,bypass,loads]

theorem saves (pos : 0 < d) (a : Array UInt8) (n k : Nat) :
    sourceBytes a d n (budget d n k) + 8*benefit (quota d 8) k (n/8) = n := by
  rw [charge,budget]
  have := price (quota_pos pos 8) k (n/8)
  omega

theorem unbeatable (pos : 0 < d) (a : Array UInt8) (n k : Nat) {c : Trace}
    (ok : Legal (quota d 8) k c) :
    sourceBytes a d n (budget d n k) ≤ 8*((n/8)-hits c (quota d 8) 0 (n/8)) + n%8 := by
  have := ok.upper (quota_pos pos 8) (n/8)
  have := saves pos a n k
  omega

theorem footprint (a : Array UInt8) (d n k : Nat) :
    (table a d (budget d n k)).size ≤ min k (min d (n/8)) ∧
    (fragment a d (8*(n/8)) (n%8)).length ≤ 7 := by
  rw [slots,size,budget,reserve,need]
  have := quota_le d 8
  omega

end RCompress.Zstd.XXH.Periodic
