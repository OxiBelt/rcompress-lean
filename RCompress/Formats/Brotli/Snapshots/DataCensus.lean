import RCompress.Formats.Brotli.Snapshots.PooledExecution
import RCompress.Formats.Brotli.Snapshots.PaletteCeiling
import RCompress.Formats.Shared.Masks.MaskCampaign

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Pool
open Shared Shared.Masks

def deployment (s : Standard) (m : Tile.Layout) (tax : Nat) :=
  let l := Repeated.lib s
  let strategy := Inspect.dispatch Repeated.quota tax
  allocate (palette m) l (strategy l Repeated.file.tables.map.pairs)

theorem oneSource (f : Builder) (l : Library) (xs : List Need) (unit : l.count = 1) :
    cost (allocate f l xs) = used (indexed f (l.fetch 0) (demand xs 0)) := by
  rw [cost,view,unit]
  simp

theorem payload (s : Standard) (m : Tile.Layout) (tax : Nat) :
    cost (deployment s m tax) = used (indexed (palette m) s.dict.words 2048) := by
  rw [deployment,Repeated.chosen,oneSource _ _ _ (Repeated.count s),Repeated.amount]
  rfl

theorem endToEnd (s : Standard) (m : Tile.Layout) (tax : Nat)
    (ok : available s.dict.words 2048 m) :
    cost (deployment s m tax) ≤ 9440 ∧
    ∀ k wire, Pool.decode (palette m) (Inspect.dispatch Repeated.quota tax)
        s false Repeated.file.put k wire = Shared.inflate s Repeated.file k wire := by
  refine ⟨by rw [payload];exact ceiling s m ok,?_⟩
  intro k wire
  rw [palette,Pool.exact (safe m 16 (fun _ => .compact)),Shared.via_file s Repeated.valid]

theorem unconditionally (m : Tile.Layout) (tax : Nat) :
    Pool.decode (palette m) (Inspect.dispatch Repeated.quota tax) = Shared.decompress :=
  Pool.exact (safe m 16 (fun _ => .compact)) _

end Pool

end Palette

end RCompress.Brotli.Snapshots
