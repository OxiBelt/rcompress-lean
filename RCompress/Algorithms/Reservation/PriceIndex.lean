import RCompress.Algorithms.Reservation.LinearPrices

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def quote (v k : Nat) : Option Point :=
  if k < (v+1).log2 ∧ keep v k then some (atIndex v k) else none

theorem quoteIff {v k : Nat} {q : Point} :
    quote v k = some q ↔ k ∈ positions v ∧ q = atIndex v k := by
  simp only [positions,List.mem_filter,List.mem_range,quote]
  split
  next live => simp [live,eq_comm]
  next no => simp [no]

theorem streamed {v : Nat} (live : 0 < v) :
    (List.range (v+1).log2).filterMap (quote v) = profile v := by
  rw [profile,ite_eq_right (by omega),positions]
  generalize he : List.range (v+1).log2 = items
  have good : ∀ k ∈ items, k < (v+1).log2 := by simp [← he]
  clear he
  induction items with
  | nil => rfl
  | cons i is ih =>
    have bound := good i (by simp)
    have tail := ih (fun j mem => good j (by simp [mem]))
    by_cases saved : keep v i
    · simp [quote,bound,saved] at tail ⊢
      exact tail
    · simp [quote,bound,saved] at tail ⊢
      exact tail

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
