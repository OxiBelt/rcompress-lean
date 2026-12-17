import RCompress.Algorithms.Reservation.JumpPrices

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

/-- Slot-write requests. Stable capacity dispatches one ordinary put
    per input. On growth, the output is part of the new array. -/
def work (x y : Bill) (n : Nat) :=
  if x.held < y.held then y.held else n

def transient (x y : Bill) :=
  if x.held < y.held then x.held+y.held else x.held

theorem exactWork {x y : Bill} (edge : Crosses x y) (n : Nat) :
    x.writes + work x y n ≤ y.writes+n ∧
      work x y n + (if x.held < y.held then n else 0) = writes x y+n := by
  have bound := edge.priced.2.1
  unfold work
  unfold writes materialize at bound ⊢
  by_cases lt : x.held < y.held <;> simp only [lt,↓reduceIte,and_true] at bound ⊢ <;> omega

theorem paired {x y z : Bill} (xy : Crosses x y) (yz : Crosses y z) (n k : Nat) :
    work x z (n+k) ≤ work x y n + work y z k := by
  have low := xy.priced.1
  have high := yz.priced.1
  unfold work
  split <;> split <;> split <;> omega

theorem peakBill {a : Control} {w n : Nat} {plan : List Nat} (ok : Ready a w n plan) : a.bill.held ≤ a.bill.peak := by
  obtain ⟨past,_,_,_,bill⟩ := ok
  cases past <;> rw [bill] <;> simp [current,empty]

theorem peak {x y : Bill} (step : Crosses x y) (live : y.held ≤ y.peak) :
    transient x y ≤ y.peak := by
  have bound := step.priced
  rw [transient]
  split <;> grind

end Batch

end Buffer

end RCompress.LZ.Reservation
