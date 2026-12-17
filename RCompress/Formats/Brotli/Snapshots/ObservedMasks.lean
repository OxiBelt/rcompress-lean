import RCompress.Formats.Brotli.Snapshots.FirstFlags
import RCompress.Formats.Brotli.Segmentation.StoredMasks

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

def image (xs : Bytes) : Pair := observe (0,0) xs

def stamp (m : Tile.Layout) (xs : Bytes) := Tile.snapshot m xs

def unpack (n : Nat) (v : UInt64) : Pair :=
  (Tile.readMask v n (.shift 0),Tile.readMask v n .ferment)

theorem packed (m : Tile.Layout) (xs : Bytes) :
    stamp m xs = Tile.packMasks (image xs).1 (image xs).2 := by
  change Tile.packMasks (Tile.mask m (.shift 0) 0 xs) (Tile.mask m .ferment 0 xs) = _
  rw [Tile.maskEq m (.shift 0) xs (widthPos _),Tile.maskEq m .ferment xs (widthPos _)]
  rfl

theorem readback (m : Tile.Layout) {xs : Bytes} (short : xs.length ≤ 32) :
    unpack xs.length (stamp m xs) = image xs := by
  simp only [unpack,stamp,Tile.readBack short,image,observe]

theorem sameStamp (a b : Tile.Layout) {xs ys : Bytes} (len : xs.length = ys.length)
    (short : xs.length ≤ 32) : stamp a xs = stamp b ys ↔ image xs = image ys := by
  constructor
  · intro h
    rw [←readback a short,←readback b (show ys.length ≤ 32 by omega),len,h]
  · intro h;rw [packed,packed,h]

def support (vs : List UInt64) := vs.eraseDups
def labels (m : Tile.Layout) (words : List Bytes) := words.map (stamp m)

theorem support_iff (m : Tile.Layout) (words : List Bytes) (v : UInt64) :
    v ∈ support (labels m words) ↔ ∃ x ∈ words, stamp m x = v := by
  rw [support,List.mem_eraseDups,labels,List.mem_map]

theorem distinct (vs : List UInt64) : (support vs).Nodup := Tile.unique _

theorem coverage (vs : List UInt64) : vs ⊆ support vs := fun _ h => List.mem_eraseDups.mpr h

theorem smallest (vs ws : List UInt64) (all : vs ⊆ ws) :
    (support vs).length ≤ ws.length :=
  (distinct vs).length_le_of_subset (fun _ h => all (List.mem_eraseDups.mp h))

theorem agrees (a b : Tile.Layout) (ws : List Bytes) : labels a ws = labels b ws := by
  exact List.map_congr_left fun xs _ => (packed a xs).trans (packed b xs).symm

end Palette

end RCompress.Brotli.Snapshots
