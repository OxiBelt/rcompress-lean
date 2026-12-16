import Std.Data.HashMap.Lemmas
import RCompress.Algorithms.Waves.PreferenceSlice

namespace RCompress.LZ.Wave.Preference.Key
open Std

variable {α : Type} {g : Preference α}

abbrev Bins (α : Type) := HashMap UInt64 (List α)

def read (t : Bins α) (i : UInt64) := t[i]?.getD []

variable (k : Key g)

def insert (x : α) (t : Bins α) :=
  let i := k.code x
  t.insert i (g.put x (read t i))

def bins (xs : List α) : Bins α := xs.foldr k.insert ∅

theorem read_insert (t : Bins α) (i : UInt64) (x : α) :
    read (k.insert x t) i =
      if k.code x = i then g.put x (read t i) else read t i := by
  simp only [read,insert,HashMap.getElem?_insert,beq_iff_eq]
  split
  next eq => rw [eq];rfl
  next => rfl

theorem project (xs : List α) (i : UInt64) :
    read (k.bins xs) i = k.slice i (g.prune xs) := by
  induction xs with
  | nil => simp [bins,read,slice,Preference.prune]
  | cons x xs ih =>
    change read (k.insert x (k.bins xs)) _ = k.slice _ (g.put x (g.prune xs))
    rw [k.read_insert,k.put,ih]

theorem matches_slice (xs : List α) (i : UInt64) :
    read (k.bins xs) i = g.prune (k.slice i xs) :=
  (k.project xs i).trans (k.restrict i xs)

theorem locate (xs : List α) (x : α) :
    x ∈ read (k.bins xs) (k.code x) ↔ x ∈ g.prune xs := by
  rw [matches_slice,k.lookup]

theorem occupants (xs : List α) (i : UInt64) :
    (read (k.bins xs) i).length ≤ (k.slice i xs).length := by
  rw [matches_slice]
  exact g.length _

end RCompress.LZ.Wave.Preference.Key
