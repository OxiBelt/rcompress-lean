import RCompress.Algorithms.Reservation.ReserveHistory

namespace RCompress.LZ.Reservation

namespace Buffer

/-- Before a byte arrives, increase capacity only if the current
    window is full and the controller requests another reservation. -/
def growRing (s : Ring) (target : Nat) :=
  if s.cells.size < target then resize s target else s

def put (a : History) (x : UInt8) : History :=
  let next := request a.control a.ring.used
  ⟨next,(growRing a.ring next.bill.held).put x⟩

variable {a : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem Holds.growRing (ok : Holds a w plan h) :
    let next := request a.control a.ring.used
    (Buffer.growRing a.ring next.bill.held).Holds next.bill.held h := by
  intro next
  rcases ok.increment with eq|⟨all,_,bigger⟩
  · change next.bill.held = _ at eq
    rw [Buffer.growRing,eq,ite_eq_right (by rw [ok.2.capacity];omega)]
    exact ok.2
  · have lt : a.control.bill.held < next.bill.held := by
      rw [← all]
      exact bigger
    rw [Buffer.growRing,ite_eq_left (by rwa [ok.2.capacity])]
    exact restored ok.2 (Nat.le_of_eq all) lt

theorem Holds.put (ok : Holds a w plan h) (x : UInt8) :
    Holds (Buffer.put a x) w plan (h++[x]) := by
  refine ⟨?_,ok.growRing.put x⟩
  dsimp only [Buffer.put]
  rw [ok.size.2.2,List.length_append,List.length_singleton,
    show min w (h.length+1) = min w (min w h.length+1) by omega]
  exact ok.1.advance

end Buffer

end RCompress.LZ.Reservation
