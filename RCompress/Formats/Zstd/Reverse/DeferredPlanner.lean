import RCompress.Formats.Zstd.Reverse.DeferredRecovery

namespace RCompress.Zstd.Backward.Deferred.Bank
open LZ Wave Wave.Joint

abbrev Cell := Joint.Row State Unit

def core (r : Joined.Request) (b : Repeats) := (machine ⟨r,b⟩).tariff

theorem same (r : Joined.Request) (b c : Repeats) (g : Graph)
    (w cap i : Nat) (f : Lookup State Unit) :
    Joint.step (core r b) g w cap i f = Joint.step (core r c) g w cap i f := by
  rfl

theorem stores (r : Joined.Request) (b c : Repeats) (g : Graph)
    (w cap slots n : Nat) :
    Joint.Ring.run (core r b) g w cap slots n = Joint.Ring.run (core r c) g w cap slots n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Joint.Ring.run,Joint.Ring.run,ih]
    rfl

def prepare (r : Joined.Request) : List Cell :=
  Joint.Ring.initial (core r Zstd.initial) r.work.restricted r.width r.work.cap 0
    (min (span r.work.restricted) r.source.length)

def settle (r : Joined.Request) (xs : List Cell) (b : Repeats) :=
  Joint.finish (core r b) xs

def solveMany (r : Joined.Request) (starts : List Repeats) :=
  let xs := prepare r
  starts.map (settle r xs)

theorem shared (r : Joined.Request) (b : Repeats) :
    settle r (prepare r) b = solve ⟨r,b⟩ := by
  change Joint.finish (core r b) (prepare r) =
    Joint.Ring.search (core r b) r.work.restricted r.width r.work.cap 0
      (min (span r.work.restricted) r.source.length)
  rw [prepare,Joint.Ring.search,Joint.Ring.initial,Joint.Ring.initial,Joint.Ring.store,Joint.Ring.store,stores r Zstd.initial b]
  rfl

theorem batch (r : Joined.Request) (starts : List Repeats) :
    solveMany r starts = starts.map (fun b => solve ⟨r,b⟩) := by
  exact List.map_congr_left (fun b _ => shared r b)

end RCompress.Zstd.Backward.Deferred.Bank
