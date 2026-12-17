import RCompress.Algorithms.Reservation.OneReserve

namespace RCompress.LZ.Reservation

namespace Buffer

def load (a : History) (xs : Bytes) := xs.foldl put a

def start (plan : List Nat) (prior : Bytes) := load (create plan) prior

variable {a : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem Holds.load (ok : Holds a w plan h) (xs : Bytes) :
    Holds (Buffer.load a xs) w plan (h++xs) := by
  induction xs generalizing a h with
  | nil => simpa [Buffer.load] using ok
  | cons x xs ih =>
    simpa only [Buffer.load,List.foldl_cons,List.append_assoc,List.singleton_append]
      using ih (ok.put x)

theorem split (a : History) (u v : Bytes) :
    load a (u++v) = load (load a u) v := by
  rw [load,List.foldl_append];rfl

theorem started (ord : Steps w plan) (prior : Bytes) :
    Holds (start plan prior) w plan prior := (atStart ord).load prior

theorem invoice (ord : Steps w plan) (xs : Bytes) :
    (start plan xs).control.bill = atDemand (min w xs.length) plan ∧
      (start plan xs).ring.used = min w xs.length :=
  ⟨(started ord xs).charge,(started ord xs).size.2.2⟩

end Buffer

end RCompress.LZ.Reservation
