import RCompress.Algorithms.Reservation.CursorSchedule

namespace RCompress.LZ.Reservation

namespace Buffer

variable {c : Control} {w n : Nat} {plan : List Nat}

theorem Ready.advance (ok : Ready c w n plan) :
    Ready (request c n) w (min w (n+1)) plan := by
  have bounds := ok.billEq
  have terminal := ok.endIff
  obtain ⟨past,ord,eq,live,bill⟩ := ok
  have size : c.bill.held = top past := bill ▸ (fields past).1
  rw [request]
  split
  next low =>
    rw [Nat.min_eq_right (by omega)]
    exact ⟨past,ord,eq,keep live (by omega),bill⟩
  next full =>
    cases left : c.pending with
    | nil =>
      have high := terminal.mp left
      rw [show min w (n+1) = n by omega]
      exact ⟨past,ord,eq,live,bill⟩
    | cons y ys =>
      rw [left,List.reverse_cons,List.append_assoc,List.singleton_append] at eq
      subst plan
      have ⟨lt,high⟩ := stillDue ord
      rw [Nat.min_eq_right (by omega)]
      refine ⟨y::past,ord,rfl,⟨by omega,by omega⟩,?_⟩
      dsimp only [current]
      rw [size,bill,(fields past).2]

theorem Ready.growth (ok : Ready c w n plan) :
    (request c n).bill.held = c.bill.held ∨
      (c.bill.held = n ∧ n < w ∧ n < (request c n).bill.held) := by
  have bounds := ok.billEq
  have later := ok.advance.billEq
  by_cases low : n < c.bill.held
  · left;rw [request,ite_eq_left low]
  · omega

end Buffer

end RCompress.LZ.Reservation
