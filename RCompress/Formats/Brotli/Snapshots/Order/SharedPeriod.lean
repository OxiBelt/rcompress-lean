import RCompress.Formats.Brotli.Snapshots.Order.AllOrders

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

open Palette
variable (h : Filter) (v : Policy) (us : Menu) (m : Segment.Tile.Layout)

def builder : Builder :=
  fun _ ws => Page.freeze (Prune.install h v us (labels m ws))

theorem refine : Prune.builder h v us m = Tail.builder v us m := by
  funext n ws
  simp only [Prune.builder,Tail.builder,sameCache]

theorem ordinary (s : Standard) (cap : Nat) {k : Nat} {xs out : Bytes} :
    (Palette.install (Prune.builder h v us m) cap (Brotli.ordinary s)).inflate
        s.context false k xs = some out ↔
    out.length ≤ k ∧ Brotli.Stream s.context (Brotli.ordinary s) false xs out := by
  rw [refine,Tail.ordinary]
  exact Brotli.decode_iff

theorem shared (plan : Shared.Masks.Plan) {s : Standard} {large : Bool} {raw xs out : Bytes}
    {k : Nat} :
    Pool.decode (Prune.builder h v us m) plan s large raw k xs = some out ↔
      out.length ≤ k ∧ Shared.Represents s large raw xs out := by
  rw [refine,Tail.shared,Shared.decompress_iff]

theorem bounded (l : Shared.Masks.Library) (xs : List Shared.Masks.Need) :
    Pool.cost (Pool.allocate (Prune.builder h v us m) l xs) ≤
      8*Shared.Masks.footprint l xs := by
  rw [refine]
  exact Tail.retained ..

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
