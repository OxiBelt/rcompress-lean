import RCompress.Formats.Shared.Masks.WordKeys
import RCompress.Formats.Shared.Masks.MaxArray

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

abbrev Rows := Array (Array UInt64)
abbrev Pool := Array Rows

def blank : Rows := Array.replicate 28 #[]

theorem emptyRows (m : Tile.Layout) (w : WordList) :
    (Page.rows m 0 w 28).toArray = blank := by
  apply Array.toList_inj.mp
  simp [blank,Page.rows,Cached.seed,List.map_const']

def generate (m : Tile.Layout) (l : Library) (i k : Nat) : Rows :=
  if k = 0 then blank else (Page.rows m k (l.fetch i) 28).toArray

theorem materialized (m : Tile.Layout) (l : Library) (i k : Nat) :
    generate m l i k = (Page.rows m k (l.fetch i) 28).toArray := by
  rw [generate]
  split
  next h => subst k;exact (emptyRows ..).symm
  next => rfl

/-- Build each named bank at most once. Unrequested keys share a
    constant empty descriptor, irrespective of row populations. -/
@[noinline] def allocate (m : Tile.Layout) (l : Library) (xs : List Need) : Pool :=
  let caps := capacities l.count xs
  (Array.range l.count).map fun i => generate m l i (caps[i]?.getD 0)

theorem poolSize (m : Tile.Layout) (l : Library) (xs : List Need) :
    (allocate m l xs).size = l.count := by simp [allocate]

theorem readPool (m : Tile.Layout) (l : Library) (xs : List Need) {i : Nat}
    (ok : i < l.count) :
    (allocate m l xs)[i]? =
      some (Page.rows m (demand xs i) (l.fetch i) 28).toArray := by
  simp [allocate,ok,cap xs ok,materialized]

theorem unused (m : Tile.Layout) (l : Library) (xs : List Need) {i : Nat}
    (ok : i < l.count) (noneFor : ∀ x ∈ xs, x.key = i → x.limit = 0) :
    (allocate m l xs)[i]? = some blank := by
  have le := (threshold xs i 0).mpr (fun x h key => Nat.le_of_eq (noneFor x h key))
  rw [readPool m l xs ok,show demand xs i = 0 by omega,emptyRows]

end RCompress.Shared.Masks
