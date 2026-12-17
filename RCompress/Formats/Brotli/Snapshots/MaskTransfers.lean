import RCompress.Formats.Brotli.Snapshots.StoredPair
import RCompress.Formats.Brotli.Snapshots.PairCensus

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

def fromRow (p : Payload) (i : Nat) (xs : Bytes) (op : Rewrite) (all : Bool) : Option Bytes :=
  (p.load i xs.length).map fun marks => Tile.execute op all xs (Snapshots.select marks op)

def edit (p : Payload) (i : Nat) (xs : Bytes) (t : Transform) : Option Bytes := do
  let body ← match t.op with
    | .all op => fromRow p i xs op true
    | .first op => some (leading op xs)
    | other => some (other.run xs)
  return t.lead ++ body ++ t.trail

theorem applyEq {words : List Bytes} {i : Nat} {xs : Bytes}
    (hit : words[i]? = some xs) (short : xs.length ≤ 31) (op : Rewrite) (all : Bool) :
    fromRow (pack words) i xs op all = some (applyUnits op all xs) := by
  simp only [fromRow,atWord hit short,Option.map_some,initial,selected,Tile.sameEngine]

theorem editEq {words : List Bytes} {i : Nat} {xs : Bytes}
    (hit : words[i]? = some xs) (short : xs.length ≤ 31) (t : Transform) :
    edit (pack words) i xs t = some (t.run xs) := by
  rw [edit,Transform.run]
  cases t.op with
  | all op =>
    simp only [applyEq hit short,Action.run];rfl
  | first op =>
    simp only [leadingEq,Action.run];rfl
  | _ => rfl

theorem bankRead {words : List Bytes} {i : Nat} {xs : Bytes}
    (hit : words[i]? = some xs) (short : xs.length ≤ 31) (ts : Array Transform) :
    ts.map (edit (pack words) i xs) = ts.map (fun t => some (t.run xs)) := by
  rw [show edit (pack words) i xs = fun t => some (t.run xs) from funext (editEq hit short)]

end Ordinal

end RCompress.Brotli.Snapshots
