import RCompress.Algorithms.Reservation.PendingHistory

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

def issue (b : Bill) (y : Nat) := Bill.mk y (b.held+y) (b.writes+y)

def seek (goal : Nat) (b : Bill) : List Nat → Control
  | [] => ⟨[],b⟩
  | y::ys =>
    if goal ≤ b.held then ⟨y::ys,b⟩
    else seek goal (issue b y) ys

def route (a : Control) (goal : Nat) := seek goal a.bill a.pending

variable {w n y : Nat} {b : Bill} {ys plan : List Nat}

theorem next (ready : Ready ⟨y::ys,b⟩ w n plan) :
    b.held < y ∧ y ≤ w ∧ Ready ⟨ys,issue b y⟩ w (b.held+1) plan := by
  have lo := ready.billEq.2.1
  have waiting := waitAt ready lo (Nat.le_refl _)
  have limit : b.held < w := by
    have hi := ready.billEq.2.2
    exact Nat.lt_of_le_of_ne hi (fun eq => List.cons_ne_nil _ _ (ready.endIff.mpr eq))
  have live := waiting.advance
  simp only [request,Nat.lt_irrefl,↓reduceIte,Nat.min_eq_right limit] at live
  have ⟨_,a,c⟩ := live.billEq
  exact ⟨a,c,live⟩

theorem toEnd {goal : Nat} (ready : Ready ⟨ys,b⟩ w n plan) (later : n ≤ goal) :
    Ready (seek goal b ys) w (min w goal) plan := by
  induction ys generalizing n b with
  | nil =>
    have done := ready.endIff.mp rfl
    have bound := ready.billEq.2
    rw [seek]
    exact waitAt ready (by omega) (by rw [done];omega)
  | cons y ys ih =>
    rw [seek]
    split
    next reached =>
      have bound := ready.billEq.2
      exact waitAt ready (by omega) (by dsimp only;omega)
    next further =>
      obtain ⟨_,_,ok⟩ := next ready
      exact ih ok (by omega)

theorem ready {a : Control} (old : Ready a w n plan) (goal : Nat) (later : n ≤ goal) :
    Ready (route a goal) w (min w goal) plan := toEnd old later

end Batch

end Buffer

end RCompress.LZ.Reservation
