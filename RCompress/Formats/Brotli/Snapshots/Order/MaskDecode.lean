import RCompress.Formats.Brotli.Snapshots.Order.MaskInstall

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

open Palette
variable (g : Gather) (v : Policy) (m : Segment.Tile.Layout)

def builder : Builder :=
  fun _ ws => Page.freeze (Scored.install g v (labels m ws))

theorem refinement : Scored.builder g v m = Ranges.builder v m := by
  funext n ws
  simp only [Scored.builder,Ranges.builder,installed]

theorem ordinary (s : Standard) (cap : Nat) {k : Nat} {xs out : Bytes} :
    (Palette.install (Scored.builder g v m) cap (Brotli.ordinary s)).inflate
        s.context false k xs = some out ↔
    out.length ≤ k ∧ Brotli.Stream s.context (Brotli.ordinary s) false xs out := by
  rw [refinement]
  exact Ranges.ordinary ..

theorem shared (plan : Shared.Masks.Plan) {s : Standard} {large : Bool} {raw xs out : Bytes}
    {k : Nat} :
    Pool.decode (Scored.builder g v m) plan s large raw k xs = some out ↔
      out.length ≤ k ∧ Shared.Represents s large raw xs out := by
  rw [refinement]
  exact Ranges.shared ..

theorem pooled (l : Shared.Masks.Library) (xs : List Shared.Masks.Need) :
    Pool.cost (Pool.allocate (Scored.builder g v m) l xs) ≤ 8*Shared.Masks.footprint l xs := by
  rw [refinement]
  exact Ranges.pooled ..

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
