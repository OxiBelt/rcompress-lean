import RCompress.Formats.Brotli.Snapshots.Order.CompleteRows
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointDecoder

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette

/-- The bounded support gate precedes every subset allocation.
    Keep the original stamps as a total fallback. -/
@[noinline] def install (vs : List UInt64) : Page.Cache :=
  match Online.build 16 vs with
  | none => Page.raw vs
  | some s =>
    let result := standard s.table.toList vs
    Page.Ends.fallback vs result.2

theorem saved (vs : List UInt64) (i : Nat) : (install vs).get i = vs[i]? := by
  rw [install]
  cases h : Online.build 16 vs with
  | none => simp [Page.raw]
  | some s =>
    simp only [Page.Ends.fallback]
    split
    · exact (localBest (Online.invariant h).1 _).2.1 _
    · simp [Page.raw]

theorem guarded (vs : List UInt64) : (install vs).bytes ≤ 8*vs.length := by
  rw [install]
  cases Online.build 16 vs with
  | none => simp [Page.raw]
  | some s =>
    simp only [Page.Ends.fallback]
    split
    next h => exact h
    next => simp [Page.raw]

theorem minimal {vs other : List UInt64} (small : (support vs).length ≤ 16)
    (len : vs.length ≤ 2048) (shape : Dyadic vs.length)
    (u : Nat) (allowed : Dyadic u) (valid : Represents other vs) :
    (install vs).bytes ≤ (Page.Ends.table u other vs).bytes := by
  have yes : Online.build 16 vs ≠ none := fun h =>
    (Nat.not_lt.mpr small) ((Online.failed ..).mp h)
  obtain ⟨s,h⟩ := Option.ne_none_iff_exists'.mp yes
  have rep := (Online.invariant h).1
  have fit : s.table.toList.length ≤ 16 := by rwa [sizeEq rep]
  have better := unrestricted rep fit shape len u allowed valid
  simp only [install,h,Page.Ends.fallback]
  split
  · exact better
  · simp only [Page.raw,List.size_toArray];omega

def builder (m : Segment.Tile.Layout) : Builder :=
  fun _ ws => Page.freeze (Pages.install (labels m ws))

theorem contract (m : Segment.Tile.Layout) : Verified (Pages.builder m) := by
  intro n ws
  constructor
  · intro i xs hit small
    simp only [Pages.builder,Page.freeze,saved,labels,List.getElem?_map,hit,Option.map_some,
      readback m (by omega : xs.length ≤ 32)]
  · intro i h _
    simp [Pages.builder,Page.freeze,saved,labels,h]

theorem within (m : Segment.Tile.Layout) : Pool.Within (Pages.builder m) := by
  intro n ws
  have h := Pages.guarded (labels m ws)
  rw [labels,List.length_map] at h
  exact h

end Pages

end RCompress.Brotli.Snapshots.OrderDP
