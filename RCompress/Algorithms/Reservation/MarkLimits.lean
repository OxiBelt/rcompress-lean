import RCompress.Algorithms.Reservation.MarkEffort

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Capped

structure Resources where
  words : Nat
  reads : Nat
  deriving DecidableEq, Repr

def Allows (budget use : Resources) :=
  use.words ≤ budget.words ∧ use.reads ≤ budget.reads

instance (budget use : Resources) : Decidable (Allows budget use) := by
  unfold Allows
  infer_instance

def installed (m : Packed) : Resources := ⟨m.bits.size,m.high⟩

abbrev Result := Except Miss Packed

/-- The footprint of a full request, including reconstruction on
    success. It can be computed without invoking the backward walk. -/
def required : Result → Resources
  | .ok m => ⟨m.bits.size,m.reads+m.high⟩
  | .error e => ⟨e.words,e.reads⟩

def observed : Result → Resources
  | .ok m => ⟨m.bits.size,m.reads+(replay m).2⟩
  | .error e => ⟨e.words,e.reads⟩

theorem honest (p : Budget) (v : Nat) :
    required (buildPacked p v) = observed (buildPacked p v) := by
  cases report : buildPacked p v with
  | error e => rfl
  | ok m => rw [required,observed,(paid report).2.1]

theorem trans {x y z : Resources} (xy : Allows x y) (yz : Allows y z) : Allows x z :=
  ⟨Nat.le_trans yz.1 xy.1,Nat.le_trans yz.2 xy.2⟩

theorem initial {q : Resources} :
    Allows q (installed seedState) ↔ 0 < q.words := by
  change (1 ≤ q.words ∧ 0 ≤ q.reads) ↔ _
  omega

end Capped

end Marks

end RCompress.LZ.Reservation
