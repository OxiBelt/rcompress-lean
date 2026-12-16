import RCompress.Formats.Zstd.Reverse.DeferredTerminal

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint RCompress.Zstd.Joined.Stored

structure State where
  base : Compact.Position
  openFees : Pending
  deriving Repr, BEq, DecidableEq, Inhabited

def transition (u : Bool) (t : Token) (s : State) : State × Nat :=
  let current := Compact.act u t s.base
  let charges := Deferred.next t s.openFees
  (⟨current.1,charges.1⟩,current.2-billed s.base.late.done t+charges.2)

def endFee (r : Repeats) (s : State) :=
  16 + (s.base.late.resolve 0).2 + due s.openFees r 0

def engine (u : Bool) (n : Nat) (r : Repeats) : Machine State where
  empty := ⟨Compact.atRow u n [],[]⟩
  next := transition u
  close := endFee r

theorem debit (u : Bool) (t : Token) (s : State) :
    (transition u t s).2 + billed s.base.late.done t =
      (Compact.act u t s.base).2 + (Deferred.next t s.openFees).2 := by
  have h := enough u s.base t
  simp only [transition]
  omega

theorem shape (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    ((engine u n r).record ts).state =
    ⟨((Compact.tariff u n).record ts).state,pending ts⟩ := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Machine.record,ih]
    rfl

theorem compact (u : Bool) (n : Nat) (ts : List Token) :
    ((Compact.tariff u n).record ts).state.late = (Joined.account ts).1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (Joined.move ((Compact.tariff u n).record ts).state.late t).1 = _
    rw [ih]
    rfl

theorem marker (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    let s := ((engine u n r).record ts).state
    s.base.late.done = s.openFees.isEmpty ∧ s.openFees.length ≤ 3 := by
  rw [shape]
  dsimp only
  rw [compact,Joined.tag,terminal]
  exact ⟨rfl,size ts⟩

end RCompress.Zstd.Backward.Deferred
