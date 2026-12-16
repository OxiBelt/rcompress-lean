import RCompress.Formats.Zstd.Reverse.PriceReverse
import RCompress.Formats.Zstd.Reverse.DeferredState
import RCompress.Formats.Zstd.Reverse.DeferredEquation
import RCompress.Formats.Zstd.Reverse.DeferredTariff

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ Wave Wave.Joint RCompress.Zstd.Joined.Stored

structure State where
  base : Compact.Position
  key : Pattern
  deriving DecidableEq, Repr, BEq, Inhabited

def update (u : Bool) (t : Token) (s : State) : State × Nat :=
  let old := Compact.act u t s.base
  let price := Reduce.apply t s.key
  (⟨old.1,price.1⟩,old.2-billed s.base.late.done t+price.2)

def engine (u : Bool) (n : Nat) (r : Repeats) : Machine State where
  empty := ⟨Compact.atRow u n [],.nil⟩
  next := update u
  close s := 16+(s.base.late.resolve 0).2+due s.key.book r 0

def machine (q : Search.Query) :=
  engine (Wave.Alphabet.single q.task.source) q.task.source.length q.start

theorem shape (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    ((engine u n r).record ts).state =
      ⟨((Compact.tariff u n).record ts).state,(Reduce.run ts).1⟩ := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Machine.record]
    dsimp only
    rw [ih,Reduce.run]
    rfl

theorem debit (u : Bool) (s : State) (t : Token) :
    (update u t s).2+billed s.base.late.done t =
      (Compact.act u t s.base).2 + (Reduce.apply t s.key).2 := by
  have h := enough u s.base t
  simp only [update]
  omega

theorem balance (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    ((engine u n r).record ts).bits + explicitCost ts =
      ((Compact.tariff u n).record ts).bits + (Reduce.run ts).2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    let old := (Compact.tariff u n).record ts
    let prev := (engine u n r).record ts
    have key : prev.state = ⟨old.state,(Reduce.run ts).1⟩ := shape ..
    have eq := debit u prev.state t
    rw [key] at eq
    have mark : old.state.late.done = (pending ts).isEmpty := by
      rw [Deferred.terminal]
      change ((Compact.tariff u n).record ts).state.late.done = _
      rw [compact,Joined.tag]
    change (update u t prev.state).2+prev.bits+explicitCost (t::ts) =
      (Compact.act u t old.state).2+old.bits+_
    change prev.bits+explicitCost ts = old.bits+(Reduce.run ts).2 at ih
    rw [key,outgoing,← mark,Reduce.run]
    dsimp only at eq ⊢
    omega

theorem same (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    (engine u n r).cost ts = (Deferred.engine u n r).cost ts := by
  have left := balance u n r ts
  have old := Deferred.closes u n r ts
  have matchPrice := (sim ts).price r 0
  suffices (engine u n r).cost ts + explicitCost ts =
      (Deferred.engine u n r).cost ts + explicitCost ts from Nat.add_right_cancel this
  rw [old,Machine.cost,shape,Machine.cost]
  simp only [engine,Compact.tariff] at left ⊢
  omega

theorem cost (q : Search.Query) (ts : List Token) :
    (machine q).cost ts = (Deferred.machine q).cost ts := same ..

end RCompress.Zstd.Backward.Deferred.Reduce
