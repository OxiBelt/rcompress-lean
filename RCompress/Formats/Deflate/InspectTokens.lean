import RCompress.Algorithms.Demand.ForwardRoute
import RCompress.Algorithms.Demand.DemandBoth
import RCompress.Formats.Deflate.LiveRead

namespace RCompress.Deflate.Inspect
open LZ LZ.Demand

/-- Token-only evaluation preserves the entire suffix. -/
def read {α : Type} (op : Updates α) (mode : Restore α) (seed : α) (rule : Dynamic.Rule)
    (refill window : Nat) (history : Bytes) (limit : Nat) (bs : Bytes) :=
  match (Live.tokens rule refill bs).1 with
  | .done ts tail =>
    (forward (Fused.policy window) op mode seed history limit ts).map (·,tail)
  | _ => none

variable {α : Type} {op : Updates α} {f : Bytes → α} {mode : Restore α}

theorem expand (rule : Preserves op f) (safe : mode.Valid f)
    (window : Nat) (h : Bytes) (k : Nat) (ts : List Token) :
    forward (Fused.policy window) op mode (f []) h k ts =
      (Live.expand Tape.splitEngine window h k ts).map (meaning f h) := by
  rw [forward_eq rule safe]
  apply Option.ext
  intro answer
  rw [run_iff rule safe,Option.map_eq_some_iff]
  simp only [Live.expand_iff]
  constructor
  · rintro ⟨x,e,le,rfl⟩
    exact ⟨_,⟨e,le⟩,rfl⟩
  · rintro ⟨x,⟨e,le⟩,rfl⟩
    exact ⟨x,e,le,rfl⟩

theorem read_eq (law : Preserves op f) (ok : mode.Valid f) (rule : Dynamic.Rule)
    (refill window : Nat) (h : Bytes) (k : Nat) (bs : Bytes) :
    read op mode (f []) rule refill window h k bs =
      (readStream rule window h k bs).map (fun (xs,tail) => (meaning f h xs,tail)) := by
  rw [← Live.same rule refill Tape.splitEngine,Live.parse,read]
  cases (Live.tokens rule refill bs).1 with
  | done ts tail =>
    dsimp only
    rw [expand law ok]
    cases Live.expand Tape.splitEngine window h k ts <;> rfl
  | more | bad => rfl

theorem independent (law : Preserves op f) (ok : mode.Valid f)
    {op' : Updates α} {mode' : Restore α} (law' : Preserves op' f) (ok' : mode'.Valid f)
    (rule : Dynamic.Rule) (a b w : Nat) (h : Bytes) (k : Nat) (bs : Bytes) :
    read op mode (f []) rule a w h k bs = read op' mode' (f []) rule b w h k bs := by
  rw [read_eq law ok,read_eq law' ok']

end RCompress.Deflate.Inspect
