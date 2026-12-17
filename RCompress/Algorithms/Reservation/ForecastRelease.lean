import RCompress.Algorithms.Reservation.BatchAggregate

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

/-- Replay prices without touching payload bytes. Only the length
    of each packet, used history and pending controller influence them. -/
def forecast (a : Control) (n : Nat) : List Nat → Cost
  | [] => ⟨0,0,0⟩
  | k::ks =>
    let b := route a (n+k)
    let next := min b.bill.held (n+k)
    let tail := forecast b next ks
    ⟨writes a.bill b.bill + tail.slots, work a.bill b.bill k + tail.requests,
      max (transient a.bill b.bill) tail.peak⟩

variable {a : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem occupancy (ok : Holds a w plan h) (x : Array UInt8) :
    (push a x).ring.used = min (push a x).control.bill.held (a.ring.used+x.size) := by
  have prev := ok.size.2.2
  have next := pushed ok x
  have space := next.2.used
  have used := next.size
  rw [List.length_append,Array.length_toList (xs := x)] at space used
  omega

theorem forecastEq (ok : Holds a w plan h) (xs : Chunks) :
    forecast a.control a.ring.used (xs.map Array.size) = cost a xs := by
  induction xs generalizing h a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,forecast,cost]
    have step := ih (pushed ok x)
    rw [occupancy ok x,cursor] at step
    simp only [cursor,step]

theorem identical (ok : Holds a w plan h) (xs ys : Chunks)
    (aligned : xs.map Array.size = ys.map Array.size) : cost a xs = cost a ys := by
  rw [← forecastEq ok,← forecastEq ok,aligned]

end Batch

end Buffer

end RCompress.LZ.Reservation
