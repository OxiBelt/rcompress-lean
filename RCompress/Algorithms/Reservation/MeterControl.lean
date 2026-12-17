import RCompress.Algorithms.Reservation.AdvanceControl
import RCompress.Algorithms.Reservation.OnlineLimits

namespace RCompress.LZ.Reservation

namespace Buffer

def materialize (fromSize toSize : Nat) := if fromSize < toSize then toSize else 0

variable {c : Control} {w n : Nat} {plan : List Nat}

theorem Ready.account (ok : Ready c w n plan) :
    let next := request c n
    next.bill.writes = c.bill.writes + materialize c.bill.held next.bill.held ∧
      (next.bill.held = c.bill.held → next = c) ∧
      (c.bill.held < next.bill.held →
        next.bill.peak = c.bill.held + next.bill.held ∧ c.pending = next.bill.held::next.pending) := by
  intro next
  have le := ok.billEq
  by_cases enough : n < c.bill.held
  · have stays : next = c := by simp [next,request,enough]
    simp [stays,materialize]
  cases left : c.pending with
  | nil =>
    have stays : next = c := by simp [next,request,enough,left]
    simp [stays,materialize]
  | cons y ys =>
    have lt : c.bill.held < y := by
      obtain ⟨past,ord,eq,_,bill⟩ := ok
      rw [left,List.reverse_cons,List.append_assoc,List.singleton_append] at eq
      subst plan
      rw [bill,(fields past).1]
      exact (stillDue ord).1
    simp [next,request,enough,left,materialize,lt,Nat.ne_of_gt lt]

theorem Ready.within {p : Budget} (ok : Ready c w n plan) (valid : Valid p w plan)
    (pos : 0 < n) : c.bill.within (p.cap n) := by
  obtain ⟨eq,lo,hi⟩ := ok.billEq
  rw [eq]
  exact valid.2 n pos (by omega)

end Buffer

end RCompress.LZ.Reservation
