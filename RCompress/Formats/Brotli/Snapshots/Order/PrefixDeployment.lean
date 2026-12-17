import RCompress.Formats.Brotli.Snapshots.Order.MaterializedOrder

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette Segment

theorem standardBest (s : Standard) (n : Nat)
    {vs : List UInt64} (len : vs.length = population s.dict.words.depths n)
    (cap : (support vs).length ≤ 16)
    (u : Nat) (shape : Dyadic u) {book : List UInt64} (covers : Represents book vs) :
    (Pages.install vs).bytes ≤ (Page.Ends.table u book vs).bytes := by
  obtain ⟨power,small⟩ := standardSizes s n
  rw [←len] at power small
  exact Pages.minimal cap small power u shape covers

theorem ordinary (m : Tile.Layout) (s : Standard) (cap : Nat) :
    (Palette.install (Pages.builder m) cap (Brotli.ordinary s)).inflate s.context false =
      Brotli.decompress s := Palette.ordinaryEq (contract m) cap s

theorem shared (m : Tile.Layout) (plan : Shared.Masks.Plan) :
    Palette.Pool.decode (Pages.builder m) plan = Shared.decompress :=
  Palette.Pool.exact (contract m) plan

theorem retained (m : Tile.Layout) (l : Shared.Masks.Library) (xs : List Shared.Masks.Need) :
    Palette.Pool.cost (Palette.Pool.allocate (Pages.builder m) l xs) ≤
      8 * Shared.Masks.footprint l xs :=
  Palette.Pool.aggregate (within m) l xs

end Pages

end RCompress.Brotli.Snapshots.OrderDP
