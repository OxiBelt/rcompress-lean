import RCompress.Algorithms.Reservation.AdvanceControl

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

variable {w n m : Nat} {plan past ahead : List Nat} {a b : Control}

theorem future (ok : Steps w (ahead++past)) :
    (ahead++past).filter (fun k => decide (top past < k)) = ahead := by
  induction ahead generalizing w with
  | nil =>
    rw [List.nil_append] at ok ⊢
    apply List.filter_eq_nil_iff.mpr
    intro x mem
    have below := (ok.strict.2 x mem).2
    simp [ok.last,Nat.not_lt_of_ge below]
  | cons y ys ih =>
    rw [List.cons_append] at ok ⊢
    cases ok with
    | more prev lt =>
      have less := Nat.lt_of_le_of_lt (suffix prev).2 lt
      simp [less,ih prev]

theorem pending (live : Ready a w n plan) :
    plan.filter (fun k => decide (a.bill.held < k)) = a.pending.reverse := by
  obtain ⟨old,ok,eq,_,paid⟩ := live
  subst plan
  rw [paid,(fields old).1,future ok]

theorem unique (x : Ready a w n plan) (y : Ready b w n plan) : a = b := by
  have charge := x.billEq.1.trans y.billEq.1.symm
  have orders := pending x
  rw [charge,pending y] at orders
  cases a
  cases b
  simp only [List.reverse_inj] at orders
  congr 1
  exact orders.symm

theorem waitAt (ok : Ready a w n plan) (le : n ≤ m) (room : m ≤ a.bill.held) :
    Ready a w m plan := by
  obtain ⟨past,ord,eq,live,paid⟩ := ok
  refine ⟨past,ord,eq,?_,paid⟩
  rw [paid,(fields past).1] at room
  cases past with
  | nil => exact Nat.eq_zero_of_le_zero room
  | cons y ys => exact ⟨Nat.lt_of_lt_of_le live.1 le,room⟩

end Batch

end Buffer

end RCompress.LZ.Reservation
