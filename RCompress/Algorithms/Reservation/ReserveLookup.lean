import RCompress.Algorithms.Reservation.ReserveStream
import RCompress.Core.RingCommit

namespace RCompress.LZ.Reservation

namespace Buffer

def lookup (a : History) (d : Nat) : Option UInt8 :=
  if 0 < d ∧ d ≤ a.ring.used then some (a.ring.read d) else none

variable {a : History} {h : Bytes} {w d : Nat} {plan : List Nat}

theorem Holds.lookup (ok : Holds a w plan h) (d : Nat) :
    Buffer.lookup a d =
      if 0 < d ∧ d ≤ w ∧ d ≤ h.length then h[h.length-d]? else none := by
  rw [Buffer.lookup]
  have used := ok.size.2.2
  split
  next hit =>
    rw [ite_eq_left (by omega),ok.2.lookup d hit.1 hit.2,
      List.getElem?_eq_getElem (by omega)]
    rfl
  next bad => rw [ite_eq_right (by omega)]

theorem Holds.retained (ok : Holds a w plan h) :
    a.ring.retained = retain w h := by
  rw [ok.2.retained]
  have ⟨_,lo,hi⟩ := ok.1.billEq
  rw [retain,retain,show h.length-a.control.bill.held = h.length-w by omega]

theorem Holds.equal {b : History} {other : List Nat} (ok : Holds a w plan h)
    (ok' : Holds b w other h) :
    a.ring.retained = b.ring.retained ∧ ∀ d, Buffer.lookup a d = Buffer.lookup b d :=
  ⟨ok.retained.trans ok'.retained.symm,fun d => (ok.lookup d).trans (ok'.lookup d).symm⟩

end Buffer

end RCompress.LZ.Reservation
