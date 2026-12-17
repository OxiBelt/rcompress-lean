import RCompress.Formats.Brotli.Snapshots.SinglePass
import RCompress.Formats.Brotli.Snapshots.LabelMinimum

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

open Online

structure Directory where
  count : Nat
  indices : Wire.Narrow.Segment

def directory (s : Online.Buffer) : Directory :=
  ⟨s.stream.size,Wire.Narrow.compress s.stream.toList⟩

def Directory.index (d : Directory) (i : Nat) :=
  if i < d.count then some (d.indices.get i) else none

theorem directoryRead (s : Online.Buffer) (i : Nat) : (directory s).index i = s.stream[i]? := by
  by_cases h : i < s.stream.size
  · have live : i < s.stream.toList.length := by simpa
    simp [Directory.index,directory,h,Wire.Narrow.at_index live]
  · simp [Directory.index,directory,h]

theorem layout {k : Nat} {s : Online.Buffer} {vs : List UInt64}
    (h : Online.build k vs = some s) :
    (directory s).count = vs.length ∧
    (directory s).indices.stride = bits (support vs).length ∧
    (directory s).indices.bytes.size = (bits (support vs).length*vs.length+7)/8 := by
  obtain ⟨table,_,stream,_⟩ := invariant h
  have eq := widthEq table
  rw [sizeEq table] at eq
  have count := (output h).1
  have len : (ranks s.table.toList vs).length = vs.length := by simp [ranks]
  exact ⟨count,by change Wire.Narrow.width s.stream.toList = _;rw [stream,eq],
    by rw [directory,Wire.Narrow.length,stream,eq,len]⟩

theorem minimal {k : Nat} {s : Online.Buffer} {ws : List Bytes} {m : Tile.Layout}
    (h : Online.build k (labels m ws) = some s) {n : Nat}
    (shape : ∀ x ∈ ws, x.length = n) (fit : n ≤ 32) (b : Nat) :
    Coded ws b ↔ (directory s).indices.stride ≤ b := by
  rw [(layout h).2.1,exactWidth shape fit m]

end Palette

end RCompress.Brotli.Snapshots
