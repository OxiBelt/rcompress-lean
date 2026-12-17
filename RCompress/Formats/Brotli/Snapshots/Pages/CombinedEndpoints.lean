import RCompress.Formats.Brotli.Snapshots.Pages.EndpointPair
import RCompress.Formats.Brotli.Snapshots.Pages.UnitsCost
import RCompress.Formats.Brotli.Snapshots.Pages.GroupedRow

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

open Palette

inductive Stream where
  | single (count : Nat) (segment : Narrow.Segment)
  | sliced (fields : Fields)

def encode (u : Nat) (xs : List Nat) : Stream :=
  if u = 0 then .single xs.length (compress xs) else .sliced (Ends.build u xs)

def Stream.get (i : Nat) : Stream → Option Nat
  | .single n s => if i < n then some (s.get i) else none
  | .sliced fields => fields.lookup i

def Stream.bytes : Stream → Nat
  | .single _ s => s.bytes.size
  | .sliced fields => fields.bytes

def quote (u : Nat) (xs : List Nat) :=
  if u = 0 then Page.charge xs else Ends.cost u xs

theorem lookup (u : Nat) (xs : List Nat) (i : Nat) :
    (encode u xs).get i = xs[i]? := by
  rw [encode]
  split
  · rw [Stream.get]
    split
    next h => rw [Narrow.at_index h,List.getElem?_eq_getElem h]
    next h => exact (List.getElem?_eq_none (Nat.le_of_not_gt h)).symm
  next nz => exact Ends.exact (Nat.pos_of_ne_zero nz) xs i

theorem extentBytes (u : Nat) (xs : List Nat) :
    (encode u xs).bytes = quote u xs := by
  by_cases h : u = 0
  · simp [encode,h,Stream.bytes,quote,Narrow.length,Page.charge]
  · simp [encode,h,Stream.bytes,quote,exactCost]

structure Compressed where
  stream : Stream
  values : Narrow.Segment

def table (u : Nat) (book vs : List UInt64) : Compressed :=
  ⟨encode u (ranks book vs),compress (book.map UInt64.toNat)⟩

def Compressed.lookup (c : Compressed) (i : Nat) :=
  (c.stream.get i).map fun k => UInt64.ofNat (c.values.get k)

def Compressed.bytes (c : Compressed) := c.stream.bytes+c.values.bytes.size

theorem recovered {vs book : List UInt64} (ok : Represents book vs) (u i : Nat) :
    (table u book vs).lookup i = vs[i]? := by
  simp only [Compressed.lookup,table,lookup]
  rw [←Palette.atIndex ok i]
  cases hit : (ranks book vs)[i]? with
  | none => rfl
  | some k =>
    have lt := live ok (List.mem_of_getElem? hit)
    rw [Option.bind_some,Option.map_some,List.getElem?_eq_getElem lt,valueAt lt]

theorem stored (u : Nat) (book vs : List UInt64) :
    (table u book vs).bytes = quote u (ranks book vs)+Page.charge (book.map UInt64.toNat) := by
  simp only [Compressed.bytes,table,extentBytes,Narrow.length,Page.charge]

end Ends

end RCompress.Brotli.Snapshots.Page
