import RCompress.Cost.SurplusEvents

namespace RCompress.Deflate.Surplus
open LZ Wire PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

theorem scales_price (ls : List Nat) (k : Nat) (xs : List Nat) :
    PrefixCode.bill ls (copies k xs) = k*weight scales (width ls) xs := by
  induction xs with
  | nil => simp [copies,weight,PrefixCode.bill]
  | cons i xs ih =>
    rw [copies,List.flatMap_cons,PrefixCode.bill,List.map_append,List.sum_append,
      List.map_replicate,sum_repeat,Nat.mul_assoc]
    rw [PrefixCode.bill,copies] at ih
    rw [ih]
    simp only [weight,List.map_cons,List.sum_cons,Nat.mul_add]

theorem empty_units (ls : List Nat) (merged : Bool) :
    weight (units merged) (width ls) (List.range 14) = 0 := by
  have terms : ∀ i ∈ List.range 14, units merged i = 0 := by
    cases merged <;> decide +kernel
  have eq : (List.range 14).map (fun i => units merged i*width ls i) =
      (List.range 14).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i h
    rw [terms i h,Nat.zero_mul]
  rw [weight,eq,List.map_const',sum_repeat,Nat.mul_zero]

theorem weighted (ls : List Nat) (k : Nat) (merged : Bool) :
    PrefixCode.bill ls (Training.left (symbols k merged)) =
      weight (freq k merged) (width ls) (support merged) := by
  have base : weight scales (width ls) (support merged) = weight scales (width ls) primary := by
    cases merged <;> simp [support,weight,scales]
  have unit : weight (units merged) (width ls) (support merged) =
      width ls (last merged)+width ls 256 := by
    have pre := empty_units ls merged
    rw [weight] at pre
    cases merged <;> simp only [support,primary,weight,List.map_append,List.sum_append,pre] <;>
      simp [units,last,Nat.add_comm]
  rw [linear,base,unit,← scales_price,events]
  simp [PrefixCode.bill]

theorem fragments (k : Nat) (merged : Bool) :
    Training.right (symbols k merged) = List.replicate (k+1) 0 ∧
    Training.extras (symbols k merged) = k*5 + if merged then 5 else 0 := by
  have first (xs : Bytes) : Training.right (xs.map Token.lit) = [] ∧
      Training.extras (xs.map Token.lit) = 0 := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      simp [Training.right,Training.extras,Training.offset,Training.extra] at ih ⊢
      exact ih
  have a := (first (digitBlock k)).1
  have b := (first (digitBlock k)).2
  have num : Training.offset (.copy 1 (if merged then 257 else 258)) = some 0 ∧
      Training.offset (.copy 1 257) = some 0 ∧
      Training.extra (.copy 1 (if merged then 257 else 258)) = (if merged then 5 else 0) ∧
      Training.extra (.copy 1 257) = 5 := by cases merged <;> decide +kernel
  unfold Training.right at a
  unfold Training.extras at b
  simp only [symbols,matchesAt,Training.right,Training.extras,List.filterMap_append,a,
    List.map_append,List.sum_append,b,List.map_replicate,List.map_cons,List.sum_cons,
    num.2.2.1,num.2.2.2,sum_repeat,List.filterMap_cons,num.1,List.nil_append]
  have repeated (n : Nat) : (List.replicate n (Token.copy 1 257)).filterMap Training.offset =
      List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,num.2.1,ih]
  rw [repeated,List.replicate_succ']
  simp

end RCompress.Deflate.Surplus
