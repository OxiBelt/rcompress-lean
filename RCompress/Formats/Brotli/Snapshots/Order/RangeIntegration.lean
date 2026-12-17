import RCompress.Formats.Brotli.Snapshots.Order.RangeDecoder

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Palette

variable (v : Policy) (m : Segment.Tile.Layout)

theorem ordinary (s : Standard) (cap : Nat) {k : Nat} {xs out : Bytes} :
    (Palette.install (Ranges.builder v m) cap (Brotli.ordinary s)).inflate
        s.context false k xs = some out ↔
    out.length ≤ k ∧ Brotli.Stream s.context (Brotli.ordinary s) false xs out := by
  rw [equivalent]
  exact Prune.ordinary ..

theorem shared (plan : Shared.Masks.Plan) {s : Standard} {large : Bool} {raw xs out : Bytes}
    {k : Nat} :
    Pool.decode (Ranges.builder v m) plan s large raw k xs = some out ↔
      out.length ≤ k ∧ Shared.Represents s large raw xs out := by
  rw [equivalent]
  exact Prune.shared ..

theorem pooled (l : Shared.Masks.Library) (xs : List Shared.Masks.Need) :
    Pool.cost (Pool.allocate (Ranges.builder v m) l xs) ≤ 8*Shared.Masks.footprint l xs := by
  rw [equivalent]
  exact Prune.bounded ..

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
