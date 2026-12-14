import RCompress.Algorithms.Credit.SpanValid

namespace RCompress.LZ.Credit

/-- Number of leading tokens through the last use of history before
    the origin. b counts the currently available bytes after it. -/
def boundary (b : Nat) : List Token → Nat
  | [] => 0
  | t::ts =>
    let n := boundary (b+t.size) ts
    if (single t).seed ≤ b ∧ n = 0 then 0 else n+1

theorem count_le (b : Nat) (ts : List Token) : boundary b ts ≤ ts.length := by
  induction ts generalizing b with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [boundary,List.length_cons]
    have h := ih (b+t.size)
    split <;> omega

theorem free (b : Nat) (ts : List Token) : boundary b ts = 0 ↔ (bill ts).seed ≤ b := by
  induction ts generalizing b with
  | nil => simp [boundary,bill,empty]
  | cons t ts ih =>
    simp only [boundary,cons,thenDo,size,ih]
    have e := ih (b+t.size)
    split <;> omega

/-- The necessary and sufficient cut, including indices past the end. -/
theorem through (b i : Nat) (ts : List Token) :
    (bill (ts.drop i)).seed ≤ b+(bill (ts.take i)).size ↔ boundary b ts ≤ i := by
  induction ts generalizing b i with
  | nil => simp [boundary,bill,empty]
  | cons t ts ih =>
    cases i with
    | zero =>
      rw [List.take_zero,List.drop_zero,Nat.le_zero,free]
      rfl
    | succ i =>
      rw [List.take_succ_cons,List.drop_succ_cons,cons]
      simp only [thenDo,size,← Nat.add_assoc]
      rw [ih,boundary]
      split <;> omega

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem needBound {t : Token} (ok : Step p h t x) : (single t).seed ≤ p.window := by
  cases t with
  | lit => exact Nat.zero_le _
  | copy => exact ok.1.1

theorem within (valid : Expands p h ts x) (b : Nat) (uses : 0 < boundary b ts) :
    b+(bill (ts.take (boundary b ts))).size < p.window+max 1 p.maxLength := by
  induction valid generalizing b with
  | nil => simp [boundary] at uses
  | @cons h t ts first y step later ih =>
    simp only [boundary] at uses ⊢
    split
    next skip => rw [ite_eq_left skip] at uses;omega
    next active =>
      rw [List.take_succ_cons,cons,thenDo,size,← Nat.add_assoc]
      by_cases more : boundary (b+t.size) ts = 0
      · rw [more,List.take_zero,show (bill []).size = 0 from rfl]
        have := needBound step
        have hi := step.bounded
        rw [step.size] at hi
        omega
      · exact ih (b+t.size) (by omega)

end RCompress.LZ.Credit
