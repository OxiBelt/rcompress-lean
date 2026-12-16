import RCompress.Formats.Zstd.Reverse.DeferredPosition

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint RCompress.Zstd.Joined.Stored

theorem balance (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    ((engine u n r).record ts).bits + explicitCost ts =
      ((Compact.tariff u n).record ts).bits + (report ts).paid := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    let old := (Compact.tariff u n).record ts
    let prev := (engine u n r).record ts
    have key : prev.state = ⟨old.state,pending ts⟩ := shape ..
    have eq := debit u t prev.state
    rw [key] at eq
    have mark : old.state.late.done = (pending ts).isEmpty := by
      rw [terminal]
      change ((Compact.tariff u n).record ts).state.late.done = _
      rw [compact,Joined.tag]
    change (transition u t prev.state).2+prev.bits+explicitCost (t::ts) =
      (Compact.act u t old.state).2+old.bits+((Deferred.next t (pending ts)).2+(report ts).paid)
    change prev.bits+explicitCost ts = old.bits+(report ts).paid at ih
    rw [key,outgoing,← mark]
    dsimp only at eq
    omega

theorem closes (u : Bool) (n : Nat) (r : Repeats) (ts : List Token) :
    (engine u n r).cost ts + explicitCost ts =
      (Compact.tariff u n).cost ts + Deferred.finish r 0 ts := by
  have eq := balance u n r ts
  rw [Machine.cost,Machine.cost,shape,Deferred.finish]
  simp only [engine,endFee,Compact.tariff] at *
  omega

theorem insensitive (u : Bool) (n : Nat) (r t : Repeats) (ts : List Token) :
    (engine u n r).record ts = (engine u n t).record ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Machine.record,Machine.record,ih]
    rfl

end RCompress.Zstd.Backward.Deferred
