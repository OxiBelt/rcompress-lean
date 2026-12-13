import RCompress.Algorithms.Credit.SpanAgree
import Std

namespace RCompress.LZ.Credit
open Std

def region (b : Nat) : Token → List Nat
  | .lit _ => []
  | .copy d n => List.range' (d-(b+n)) (min n (d-b))

theorem region_iff (b j : Nat) (t : Token) : j ∈ region b t ↔ Reads t (j+b) := by
  cases t with
  | lit => simp [region,Reads]
  | copy d n => rw [region,Reads,List.mem_range'_1];omega

theorem region_length (b : Nat) (t : Token) : (region b t).length ≤ t.size := by
  cases t with
  | lit => exact Nat.zero_le _
  | copy d n => rw [region,List.length_range'];exact Nat.min_le_left ..

def mark (s : Nat × TreeSet Nat) (t : Token) :=
  (s.1+t.size,s.2.insertMany (region s.1 t))

theorem mark_iff (b j : Nat) (s : TreeSet Nat) (ts : List Token) :
    j ∈ (ts.foldl mark (b,s)).2 ↔ j ∈ s ∨ Touches ts (j+b) := by
  induction ts generalizing b s with
  | nil => simp [Touches]
  | cons t ts ih =>
    rw [List.foldl_cons,mark,ih,TreeSet.mem_insertMany_list,List.contains_iff_mem,region_iff,
      Touches,Nat.add_assoc,or_assoc]

def indices (ts : List Token) :=
  if (bill ts).seed = 0 then [] else (ts.foldl mark (0,{})).2.toList

variable {ts : List Token} {j : Nat}

theorem membership : j ∈ indices ts ↔ Touches ts j := by
  rw [indices];split
  next zero =>
    have no : ¬ Touches ts j := fun hit => Nat.not_le_of_gt (below hit) (by omega)
    simp [no]
  next =>
    rw [TreeSet.mem_toList,mark_iff]
    simp

theorem unique (ts : List Token) : (indices ts).Nodup := by
  rw [indices];split
  · exact .nil
  · exact TreeSet.distinct_toList.imp fun ne eq => ne (Nat.compare_eq_eq.mpr eq)

theorem space (ts : List Token) : (indices ts).length ≤ (bill ts).seed := by
  have sub : indices ts ⊆ List.range (bill ts).seed :=
    fun _ mem => List.mem_range.mpr (below (membership.mp mem))
  simpa using (unique ts).length_le_of_subset sub

end RCompress.LZ.Credit
