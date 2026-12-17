import RCompress.Formats.Brotli.Snapshots.Pages.PageMenu
import RCompress.Formats.Brotli.Snapshots.EarlyStop
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

structure Cache where
  bytes : Nat
  get : Nat → Option UInt64

def raw (vs : List UInt64) : Cache :=
  let a := vs.toArray
  ⟨8*a.size,fun i => a[i]?⟩

def protect (vs : List UInt64) (row : Packed) : Cache :=
  if row.bytes ≤ 8*vs.length then ⟨row.bytes,row.load⟩ else raw vs

@[noinline] def create (k : Nat) (periods : List Nat) (vs : List UInt64) : Cache :=
  match Online.build k vs with
  | none => raw vs
  | some state =>
    match Page.selected vs state.table.toList periods with
    | none => raw vs
    | some page => protect vs page

theorem cacheEq (k : Nat) (periods : List Nat) (vs : List UInt64) (i : Nat) :
    (create k periods vs).get i = vs[i]? := by
  rw [create]
  cases h : Online.build k vs with
  | none => simp [raw]
  | some state =>
    dsimp only
    cases got : Page.selected vs state.table.toList periods with
    | none => simp [raw]
    | some p =>
      simp only [protect]
      split
      · exact correct (Online.invariant h).1 got i
      · simp [raw]

theorem protectedSize (vs : List UInt64) (p : Packed) :
    (protect vs p).bytes = min p.bytes (8*vs.length) := by
  unfold protect
  split
  next h => exact (Nat.min_eq_left h).symm
  next h => simp [raw,Nat.min_eq_right (by omega : 8*vs.length ≤ p.bytes)]

theorem limited (k : Nat) (periods : List Nat) (vs : List UInt64) :
    (create k periods vs).bytes ≤ 8*vs.length := by
  rw [create]
  cases Online.build k vs with
  | none => simp [raw]
  | some s =>
    dsimp only
    cases Page.selected vs s.table.toList periods with
    | none => simp [raw]
    | some p => exact Nat.le_trans (Nat.le_of_eq (protectedSize vs p)) (Nat.min_le_right _ _)

@[noinline] def freeze (c : Cache) : RowBank :=
  ⟨c.bytes,fun i n => (c.get i).map (Palette.unpack n)⟩

def builder (m : Segment.Tile.Layout) (k : Nat) (periods : List Nat) : Builder :=
  fun _ ws => Page.freeze (create k periods (labels m ws))

theorem builderValid (m : Segment.Tile.Layout) (k : Nat) (periods : List Nat) :
    Verified (Page.builder m k periods) := by
  intro n ws
  constructor
  · intro i xs hit small
    simp only [Page.builder,Page.freeze,cacheEq,labels,List.getElem?_map,hit,Option.map_some,
      Palette.readback m (by omega : xs.length ≤ 32)]
  · intro i miss _
    simp [Page.builder,Page.freeze,cacheEq,labels,miss]

end RCompress.Brotli.Snapshots.Page
