import RCompress.Algorithms.Reservation.DirectWindow

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

def push (a : History) (xs : Array UInt8) :=
  release a.control ⟨a.ring,xs⟩

theorem staged {a : History} {w : Nat} {plan : List Nat} {h : Bytes}
    (ok : Holds a w plan h) (xs : Array UInt8) :
    Staged a.control ⟨a.ring,xs⟩ w plan (h++xs.toList) :=
  ⟨h,ok,rfl⟩

variable {a : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem pushed (ok : Holds a w plan h) (xs : Array UInt8) :
    Holds (push a xs) w plan (h++xs.toList) := verified (staged ok xs)

theorem control (ok : Holds a w plan h) (xs : Array UInt8) :
    (push a xs).control = (Buffer.load a xs.toList).control :=
  chargeEq (staged ok xs)

theorem cursor (a : History) (xs : Array UInt8) :
    (push a xs).control = route a.control (a.ring.used+xs.size) := rfl

theorem pushAppend (ok : Holds a w plan h) (xs ys : Array UInt8) :
    (push a (xs++ys)).control = (push (push a xs) ys).control ∧
    (push a (xs++ys)).ring.retained = (push (push a xs) ys).ring.retained ∧
    ∀ d, Buffer.lookup (push a (xs++ys)) d = Buffer.lookup (push (push a xs) ys) d := by
  have whole := pushed ok (xs++ys)
  have pieces := pushed (pushed ok xs) ys
  rw [Array.toList_append,← List.append_assoc] at whole
  exact ⟨Batch.unique whole.1 pieces.1,whole.equal pieces⟩

end Batch

end Buffer

end RCompress.LZ.Reservation
