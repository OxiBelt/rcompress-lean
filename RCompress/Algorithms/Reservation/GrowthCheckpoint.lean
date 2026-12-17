import RCompress.Algorithms.Reservation.GrowthPrefix

namespace RCompress.LZ.Reservation

namespace Buffer

variable {w n y : Nat} {past future : List Nat}

theorem before (ok : Steps w (future++past)) (le : n ≤ top past) :
    atDemand n (future++past) = atDemand n past := by
  induction future generalizing w with
  | nil => rfl
  | cons a later ih =>
    rw [List.cons_append] at ok ⊢
    cases ok with
    | more old lt =>
      have bound := (suffix old).2
      rw [atDemand,old.last,ite_eq_left (by omega)]
      exact ih old

theorem stillDue (ok : Steps w (future++(y::past))) :
    top past < y ∧ y ≤ w := by
  obtain ⟨shape,less⟩ := suffix ok
  cases shape with
  | more prior lt =>
    rw [prior.last]
    exact ⟨lt,less⟩

theorem consistent (ok : Steps w (future++past)) (live : Active n past) :
    atDemand n (future++past) = current past ∧
    n ≤ (current past).held ∧ (current past).held ≤ w := by
  rw [(fields past).1]
  exact ⟨(before ok (activeSize live)).trans (issuedNow live),
    activeSize live,(suffix ok).2⟩

theorem keep (live : Active n past) (small : n < top past) : Active (n+1) past := by
  cases past with
  | nil => have h : n < 0 := small;omega
  | cons y ys => exact ⟨Nat.lt_succ_of_lt live.1,small⟩

end Buffer

end RCompress.LZ.Reservation
