import RCompress.Algorithms.Reservation.JumpControl
import RCompress.Algorithms.Reservation.MeterControl

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

/-- The old and final arrays suffice. Any intervening allocation
    appears in the serial bill and is absent from the direct one. -/
def Crosses (old new : Bill) :=
  old = new ∨ (old.held < new.held ∧ old.held + new.held ≤ new.peak ∧
    old.writes + new.held ≤ new.writes)

def writes (x y : Bill) := materialize x.held y.held

variable {x y z : Bill}

theorem first {v : Nat} (lt : x.held < v) : Crosses x (issue x v) :=
  Or.inr ⟨lt,Nat.le_refl _,Nat.le_refl _⟩

theorem Crosses.trans (xy : Crosses x y) (yz : Crosses y z) : Crosses x z := by
  rcases xy with rfl|⟨a,b,c⟩
  · exact yz
  rcases yz with rfl|⟨l,m,n⟩
  · exact Or.inr ⟨a,b,c⟩
  exact Or.inr ⟨by omega,by omega,by omega⟩

theorem Crosses.priced (step : Crosses x y) :
    x.held ≤ y.held ∧ x.writes + writes x y ≤ y.writes ∧
      (x.held < y.held → x.held+y.held ≤ y.peak) := by
  rcases step with rfl|⟨lt,peak,price⟩
  · simp [writes,materialize]
  · rw [writes,materialize,ite_eq_left lt]
    exact ⟨Nat.le_of_lt lt,price,fun _ => peak⟩

theorem compose (xy : Crosses x y) (yz : Crosses y z) :
    writes x y + writes y z =
      writes x z + if x.held < y.held ∧ y.held < z.held then y.held else 0 := by
  have a := xy.priced.1
  have b := yz.priced.1
  simp only [writes,materialize]
  split <;> split <;> split <;> split <;> omega

theorem jump {w n : Nat} {plan : List Nat} {a : Control}
    (ok : Ready a w n plan) (goal : Nat) :
    Crosses a.bill (route a goal).bill := by
  obtain ⟨ys,b⟩ := a
  unfold route
  dsimp only
  induction ys generalizing n b with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rw [seek]
    split
    next => exact Or.inl rfl
    next =>
      obtain ⟨lt,_,nextReady⟩ := next ok
      exact (first lt).trans (ih _ nextReady)

end Batch

end Buffer

end RCompress.LZ.Reservation
