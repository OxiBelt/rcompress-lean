import RCompress.Formats.Brotli.Snapshots.Order.ShortBuilder

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

open Palette

def builder (v : Policy) (us : Menu) (m : Segment.Tile.Layout) : Builder :=
  fun _ ws => Page.freeze (Tail.install v us (labels m ws))

theorem contract (v : Policy) (us : Menu) (m : Segment.Tile.Layout) :
    Verified (Tail.builder v us m) := by
  intro n ws
  constructor
  · intro i xs hit small
    simp only [Tail.builder,Page.freeze,recover,labels,List.getElem?_map,hit,Option.map_some,
      readback m (by omega : xs.length ≤ 32)]
  · intro i h _
    simp [Tail.builder,Page.freeze,recover,labels,h]

theorem within (v : Policy) (us : Menu) (m : Segment.Tile.Layout) :
    Pool.Within (Tail.builder v us m) := by
  intro n ws
  have h := Tail.bounded v us (labels m ws)
  rw [labels,List.length_map] at h
  exact h

theorem ordinary (v : Policy) (us : Menu) (m : Segment.Tile.Layout) (s : Standard) (cap : Nat) :
    (Palette.install (Tail.builder v us m) cap (Brotli.ordinary s)).inflate s.context false =
      Brotli.decompress s := Palette.ordinaryEq (contract v us m) cap s

theorem shared (v : Policy) (us : Menu) (m : Segment.Tile.Layout) (plan : Shared.Masks.Plan) :
    Palette.Pool.decode (Tail.builder v us m) plan = Shared.decompress :=
  Palette.Pool.exact (contract v us m) plan

theorem retained (v : Policy) (us : Menu) (m : Segment.Tile.Layout)
    (l : Shared.Masks.Library) (xs : List Shared.Masks.Need) :
    Palette.Pool.cost (Palette.Pool.allocate (Tail.builder v us m) l xs) ≤
      8 * Shared.Masks.footprint l xs :=
  Palette.Pool.aggregate (within v us m) l xs

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
