import RCompress.Algorithms.Reservation.HistoryStrategies

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

/-- Chunk a completed token list. A zero preference falls back to
    one token so the grouping operation always makes progress. -/
def splitTokens (width : Nat) : Nat → List Token → List (List Token)
  | 0,_ => []
  | _+1,[] => []
  | k+1,t::ts =>
    let n := width-1
    (t::ts.take n) :: splitTokens width k (ts.drop n)

def group (width : Nat) (ts : List Token) := splitTokens width ts.length ts

theorem splitEq (width fuel : Nat) (ts : List Token) (enough : ts.length ≤ fuel) :
    (splitTokens width fuel ts).flatten = ts ∧
    (∀ part ∈ splitTokens width fuel ts, 0 < part.length ∧ part.length ≤ max 1 width) ∧
    (splitTokens width fuel ts).length ≤ ts.length := by
  induction fuel generalizing ts with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : ts.length = 0)]
    simp [splitTokens]
  | succ k ih =>
    cases ts with
    | nil => simp [splitTokens]
    | cons t ts =>
      rw [List.length_cons] at enough
      have ⟨eq,valid,bound⟩ := ih (ts.drop (width-1)) (by rw [List.length_drop];omega)
      rw [splitTokens]
      simp only [List.flatten_cons,List.forall_mem_cons,List.length_cons,
        List.length_take,eq,List.cons_append,List.take_append_drop]
      rw [List.length_drop] at bound
      exact ⟨trivial,⟨⟨by omega,by omega⟩,valid⟩,by omega⟩

theorem grouping (width : Nat) (ts : List Token) : (group width ts).flatten = ts :=
  (splitEq width _ ts (Nat.le_refl _)).1

theorem chunkBound {p : Limits} {h out : Bytes} {ts part : List Token} {width : Nat}
    (mem : part ∈ group width ts) (legal : Expands p h part out) :
    out.length ≤ max 1 width * max 1 p.maxLength :=
  Nat.le_trans legal.bound (Nat.mul_le_mul_right _ ((splitEq width _ ts (Nat.le_refl _)).2.1 _ mem).2)

end Scheduled
end RCompress.LZ.Reservation
