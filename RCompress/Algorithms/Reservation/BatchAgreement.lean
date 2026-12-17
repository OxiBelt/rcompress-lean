import RCompress.Algorithms.Reservation.BatchCommit

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

abbrev Chunks := List (Array UInt8)

def flatten (packets : Chunks) := packets.flatMap Array.toList

def pushAll (a : History) (packets : Chunks) := packets.foldl push a

def Same (a b : History) :=
  a.control = b.control ∧ a.ring.used = b.ring.used ∧
  a.ring.retained = b.ring.retained ∧ ∀ d, lookup a d = lookup b d

variable {a b : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem congruent (ok : Holds a w plan h) (other : Holds b w plan h) : Same a b :=
  ⟨Batch.unique ok.1 other.1,ok.size.2.2.trans other.size.2.2.symm,ok.equal other⟩

theorem appended (ok : Holds a w plan h) (packets : Chunks) :
    Holds (pushAll a packets) w plan (h++flatten packets) := by
  induction packets generalizing h a with
  | nil => simpa [pushAll,flatten] using ok
  | cons x xs ih => simpa [pushAll,flatten] using ih (pushed ok x)

theorem delivery (ok : Holds a w plan h) (packets : Chunks) :
    Same (pushAll a packets) (Buffer.load a (flatten packets)) :=
  congruent (appended ok packets) (ok.load _)

theorem cuts (ok : Holds a w plan h) {xs ys : Chunks} (eq : flatten xs = flatten ys) :
    Same (pushAll a xs) (pushAll a ys) := by
  have exact := appended ok xs
  rw [eq] at exact
  exact congruent exact (appended ok ys)

end Batch

end Buffer

end RCompress.LZ.Reservation
