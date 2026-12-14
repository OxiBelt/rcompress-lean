import RCompress.Oracle.AliasMinimum
import RCompress.Oracle.AliasCompact

namespace RCompress.Deflate.Variant.Enumeration
open LZ Wire RCompress.Deflate.Dynamic

theorem sizes {ts us : List Token} (mem : us ∈ schedules ts) :
    us.length = ts.length := by
  induction ts generalizing us with
  | nil => simp [schedules] at mem;rw [mem]
  | cons t ts ih =>
    obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,tail,rfl⟩ := List.mem_map.mp hit
    rw [List.length_cons,List.length_cons,ih tail]

theorem work (ts : List Token) :
    ((schedules ts).map (fun us => (Training.left us).length)).sum =
      2^count258 ts * (ts.length+1) := by
  rw [← volume]
  have many (a : List (List Token)) (le : a ⊆ schedules ts) :
      (a.map (fun us => (Training.left us).length)).sum = a.length * (ts.length+1) := by
    induction a with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih (fun _ h => le (List.mem_cons_of_mem _ h)),
        List.length_cons,Nat.succ_mul]
      have count : (Training.left x).length = ts.length+1 := by
        simp [Training.left,sizes (le List.mem_cons_self)]
      rw [count,Nat.add_comm]
  exact many _ (List.Subset.refl _)

def passes (ts : List Token) := if count258 ts = 0 then 1 else 2

theorem saving (ts : List Token) :
    passes ts ≤ (schedules ts).length ∧
      (passes ts < (schedules ts).length ↔ 2 ≤ count258 ts) := by
  rw [passes,volume]
  generalize count258 ts = n
  by_cases small : n < 2
  · have opts : n = 0 ∨ n = 1 := by omega
    rcases opts with rfl|rfl <;> decide
  · have bound : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ite_eq_right (by omega : ¬n = 0)]
    omega

theorem expanded (ts : List Token) : 258 * count258 ts ≤ (ts.map Token.size).sum :=
  count_length ts

end RCompress.Deflate.Variant.Enumeration
