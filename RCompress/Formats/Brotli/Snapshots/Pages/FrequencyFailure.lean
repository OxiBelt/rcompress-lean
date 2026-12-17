import RCompress.Formats.Brotli.Snapshots.Pages.PermutedBook
import RCompress.Formats.Brotli.Snapshots.Pages.GroupedRow
import RCompress.Formats.Brotli.Snapshots.ObservedMasks

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

namespace Failure

def base : List UInt64 := [255,221,153]
def earlier : List UInt64 := [221,255,153]
def later : List UInt64 := [255,153,221]

def mixed (p : Nat) : List UInt64 := List.replicate (p-1) 255 ++ [153]

def spread (p : Nat) : List UInt64 :=
  List.replicate p 221 ++ mixed p ++ mixed p ++ mixed p

def cluster (p : Nat) : List UInt64 :=
  List.replicate (2*p) 255 ++ List.replicate p 221 ++ mixed p ++ mixed p

def counts (xs : List UInt64) := base.map xs.count

def constantItems (p : Nat) (book xs : List UInt64) :=
  (((splitRows p (ranks book xs)).filter (fun ys => Narrow.width ys == 0)).map List.length).sum

theorem masks :
    [([65,65,65,65] : Bytes),[192,65,65,65],[224,65,65,65]].map
      (fun xs => Segment.Tile.packMasks (Palette.image xs).1 (Palette.image xs).2) = base :=
  by decide +kernel

theorem frequencies : counts (spread 8) = [21,8,3] ∧ counts (cluster 32) = [126,32,2] :=
  by decide +kernel

theorem moveFirst :
    constantItems 8 base (spread 8) = 0 ∧ constantItems 8 earlier (spread 8) = 8 ∧
    price 8 (ranks earlier (spread 8)) < price 8 (ranks base (spread 8)) :=
  by decide +kernel

theorem keepFirst :
    constantItems 32 base (cluster 32) = 64 ∧ constantItems 32 later (cluster 32) = 64 ∧
    Page.charge (ranks base (cluster 32)) = 40 ∧
    price 32 (ranks base (cluster 32)) = 35 ∧ price 32 (ranks later (cluster 32)) = 31 :=
  by decide +kernel
end Failure

end RCompress.Brotli.Snapshots.Page
