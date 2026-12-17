import RCompress.Algorithms.Reservation.MeterControl
import RCompress.Algorithms.Reservation.ScatterRestore

namespace RCompress.LZ.Reservation

namespace Buffer

structure History where
  control : Control
  ring : Ring
  deriving Repr

def create (plan : List Nat) : History :=
  ⟨init plan,Ring.create 0⟩

def Holds (a : History) (w : Nat) (plan : List Nat) (h : Bytes) :=
  Ready a.control w (min w h.length) plan ∧ a.ring.Holds a.control.bill.held h

theorem atStart {w : Nat} {plan : List Nat} (ok : Steps w plan) :
    Holds (create plan) w plan [] := by
  rw [Holds,List.length_nil,Nat.min_zero]
  exact ⟨initial ok,Ring.initial 0⟩

variable {a : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem Holds.size (ok : Holds a w plan h) :
    a.ring.cells.size = a.control.bill.held ∧ a.ring.cells.size ≤ w ∧
      a.ring.used = min w h.length := by
  have ⟨_,lo,hi⟩ := ok.1.billEq
  have used := ok.2.used
  have cap := ok.2.capacity
  exact ⟨cap,by omega,by omega⟩

theorem Holds.charge (ok : Holds a w plan h) :
    a.control.bill = atDemand (min w h.length) plan := ok.1.billEq.1

theorem Holds.increment (ok : Holds a w plan h) :
    let next := request a.control a.ring.used
    next.bill.held = a.control.bill.held ∨
      (h.length = a.control.bill.held ∧ h.length < w ∧ h.length < next.bill.held) := by
  rw [ok.size.2.2]
  have advance := ok.1.growth
  dsimp only
  omega

end Buffer

end RCompress.LZ.Reservation
