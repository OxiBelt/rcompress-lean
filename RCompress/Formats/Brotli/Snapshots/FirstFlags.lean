import RCompress.Formats.Brotli.Segmentation.UnitStarts
import RCompress.Formats.Brotli.Segmentation.BothWidths

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

abbrev State := Joint.Tag
abbrev Pair := List Bool × List Bool

def clip (n : Nat) (q : State) : State := (min n q.1,min n q.2)
def Valid (q : State) := q.1 < 4 ∧ q.2 < 3

/-- Observe both start masks at the supplied pair of incoming counters. -/
def observe (q : State) (xs : Bytes) : Pair :=
  (flags (.shift 0) q.1 xs,flags .ferment q.2 xs)

def gap : List Bool → Nat
  | [] => 0
  | true :: _ => 0
  | false :: xs => (gap xs)+1

def arrival (p : Pair) : State := (gap p.1,gap p.2)

theorem countdown (op : Rewrite) (xs : Bytes) (q : Nat) :
    gap (flags op q xs) = min xs.length q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    cases q with
    | zero => simp [flags,gap]
    | succ q => simp [flags,step,gap,ih]

theorem visible (q : State) (xs : Bytes) :
    arrival (observe q xs) = clip xs.length q := by
  simp [arrival,observe,countdown,clip]

theorem bound (q : State) (n : Nat) : (clip n q).1 ≤ n ∧ (clip n q).2 ≤ n :=
  ⟨Nat.min_le_left ..,Nat.min_le_left ..⟩

theorem stable (op : Rewrite) (xs : Bytes) (q : Nat) :
    flags op (min xs.length q) xs = flags op q xs := by
  rcases Nat.le_total q xs.length with low|high
  · rw [Nat.min_eq_right low]
  · rw [Nat.min_eq_left high,skipAll op (Nat.le_refl _),skipAll op high]

theorem clipped (q : State) (xs : Bytes) :
    observe (clip xs.length q) xs = observe q xs := by
  simp only [observe,clip,stable]

theorem sameInput (q r : State) (xs : Bytes) :
    observe q xs = observe r xs ↔ clip xs.length q = clip xs.length r := by
  constructor
  · intro eq;rw [←visible,←visible,eq]
  · intro eq
    exact (clipped q xs).symm.trans ((congrArg (fun p => observe p xs) eq).trans (clipped r xs))

end RCompress.Brotli.Snapshots
