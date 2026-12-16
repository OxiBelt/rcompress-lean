import RCompress.Formats.Zstd.Huffman.Alternating.CountSupport

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

/-- Evaluate the cardinality recurrence using one previous mass row. -/
def sizes (cap : Nat) : Nat → Array Nat
  | 0 => Array.ofFn (fun m : Fin (cap+1) => if m.val = 0 then 1 else 0)
  | k+1 =>
    let old := sizes cap k
    Array.ofFn (fun m : Fin (cap+1) => if m.val = 0 then 1 else
      ((values m.val).map (fun x => old[m.val-x.natAbs]?.getD 0)).sum)

theorem rows (cap k : Nat) : (sizes cap k).size = cap+1 := by
  cases k <;> rw [sizes,Array.size_ofFn]

theorem census {m cap : Nat} (hi : m ≤ cap) (k : Nat) :
    (sizes cap k)[m]?.getD 0 = (tables m k).length := by
  induction k generalizing m with
  | zero =>
    rw [sizes,Array.getElem?_ofFn,dite_eq_left (by omega),Option.getD_some,tables]
    split <;> rfl
  | succ k ih =>
    rw [sizes,Array.getElem?_ofFn,dite_eq_left (by omega),Option.getD_some,tables]
    by_cases e : m = 0
    · rw [ite_eq_left e,ite_eq_left e];rfl
    rw [ite_eq_right e,ite_eq_right e,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [List.length_map,ih (by omega)]

end RCompress.Zstd.Huffman.Alternating
