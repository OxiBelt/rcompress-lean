import RCompress.Algorithms.Reservation.MarkChanges

namespace RCompress.LZ.Reservation

namespace Marks

/-- Reference count in a half-open interval. -/
def hits (b : Words) (i k : Nat) := (List.range' i k).countP (marked b)

def rank (b : Words) (n : Nat) := hits b 0 n

def tally (b : Words) (i found reads : Nat) : Nat → Nat × Nat
  | 0 => (found,reads)
  | k+1 => tally b (i+1) (found+(if marked b i then 1 else 0)) (reads+1) k

theorem tallyEq (b : Words) (i found reads k : Nat) :
    tally b i found reads k = (found+hits b i k,reads+k) := by
  induction k generalizing i found reads with
  | zero => simp [tally,hits]
  | succ k ih =>
    rw [tally,ih]
    simp only [hits,List.range'_succ,List.countP_cons]
    congr 1 <;> omega

theorem add (b : Words) (i k m : Nat) :
    hits b i (k+m) = hits b i k + hits b (i+k) m := by
  rw [hits,← List.range'_append_1,List.countP_append]
  rfl

theorem advanceRank (b : Words) (i k : Nat) :
    rank b (i+k) = rank b i + hits b i k := by
  rw [rank,add,Nat.zero_add,rank]

theorem oneGap {b : Words} {i j : Nat} (live : i < j) (start : marked b i)
    (empty : ∀ n, i < n → n < j → marked b n = false) :
    hits b i (j-i) = 1 := by
  have no : (List.range' (i+1) (j-i-1)).countP (marked b) = 0 := by
    rw [List.countP_eq_zero]
    intro n mem
    rw [List.mem_range'_1] at mem
    rw [empty n (by omega) (by omega)]
    decide
  rw [hits,show j-i = (j-i-1)+1 by omega,List.range'_succ,List.countP_cons,no,
    ite_eq_left start]

end Marks

end RCompress.LZ.Reservation
