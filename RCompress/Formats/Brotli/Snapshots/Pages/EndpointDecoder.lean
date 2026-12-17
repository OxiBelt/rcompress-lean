import RCompress.Formats.Brotli.Snapshots.Pages.EndpointSelection
import RCompress.Formats.Brotli.Snapshots.Pages.RowMinimum
import RCompress.Formats.Brotli.Snapshots.PooledExecution

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

open Palette

def fallback (vs : List UInt64) (r : Compressed) : Cache :=
  if r.bytes ≤ 8*vs.length then ⟨r.bytes,r.lookup⟩ else Page.raw vs

@[noinline] def create (k : Nat) (us : List Nat) (vs : List UInt64) : Cache :=
  match Online.build k vs with
  | none => Page.raw vs
  | some s => fallback vs (outcome vs s.table.toList us)

theorem get (k : Nat) (us : List Nat) (vs : List UInt64) (i : Nat) :
    (Ends.create k us vs).get i = vs[i]? := by
  rw [Ends.create]
  cases h : Online.build k vs with
  | none => simp [Page.raw]
  | some s =>
    simp only [fallback]
    split
    · exact Ends.readback (Online.invariant h).1 _ _
    · simp [Page.raw]

theorem guarded (k : Nat) (us : List Nat) (vs : List UInt64) :
    (Ends.create k us vs).bytes ≤ 8*vs.length := by
  rw [Ends.create]
  cases Online.build k vs with
  | none => simp [Page.raw]
  | some s =>
    simp only [fallback]
    split
    next h => exact h
    next => simp [Page.raw]

theorem comparison {k : Nat} (cap : k ≤ 16) (us : List Nat)
    {vs : List UInt64} (small : vs.length ≤ 32768) :
    (Ends.create k us vs).bytes ≤ (Page.create k (us.map (8*·)) vs).bytes := by
  cases h : Online.build k vs with
  | none => simp [Ends.create,Page.create,h]
  | some s =>
    obtain ⟨ok,fits,_⟩ := Online.invariant h
    have len : s.table.toList.length ≤ 16 := by simp;omega
    obtain ⟨row,w⟩ := possible ok (by omega) (by omega : vs.length < 65536) (us.map (8*·))
    have better := neverMore ok len small us w
    simp only [Ends.create,Page.create,h,w,protectedSize,fallback]
    split <;> simp [Page.raw] <;> omega

def encoder (m : Segment.Tile.Layout) (k : Nat) (us : List Nat) : Builder :=
  fun _ ws => Page.freeze (Ends.create k us (labels m ws))

theorem valid (m : Segment.Tile.Layout) (k : Nat) (us : List Nat) :
    Verified (encoder m k us) := by
  intro n ws
  constructor
  · intro i xs h le
    simp only [encoder,Page.freeze,Ends.get,labels,List.getElem?_map,h,Option.map_some,
      Palette.readback m (by omega : xs.length ≤ 32)]
  · intro i h _
    simp [encoder,Page.freeze,Ends.get,labels,h]

theorem limited (m : Segment.Tile.Layout) (k : Nat) (us : List Nat) :
    Pool.Within (encoder m k us) := by
  intro n ws
  have h := guarded k us (labels m ws)
  rw [labels,List.length_map] at h
  exact h

theorem complete (m : Segment.Tile.Layout) (k cap : Nat) (us : List Nat)
    (plan : Shared.Masks.Plan) (s : Standard) :
    (Palette.install (encoder m k us) cap (Brotli.ordinary s)).inflate s.context false =
      Brotli.decompress s ∧
      Pool.decode (encoder m k us) plan = Shared.decompress :=
  ⟨ordinaryEq (valid m k us) cap s,Pool.exact (valid m k us) plan⟩

end Ends

end RCompress.Brotli.Snapshots.Page
