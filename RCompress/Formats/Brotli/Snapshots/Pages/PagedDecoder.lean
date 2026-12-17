import RCompress.Formats.Brotli.Snapshots.Pages.RowMinimum
import RCompress.Formats.Brotli.Snapshots.PooledExecution
import RCompress.Formats.Brotli.Snapshots.PaletteCeiling

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

open Shared

def standardRows := Page.builder .flat 16 pageWidths

theorem ordinary (k : Nat) (s : Standard) :
    (Palette.install standardRows k (Brotli.ordinary s)).inflate s.context false =
      Brotli.decompress s :=
  ordinaryEq (builderValid .flat 16 pageWidths) k s

theorem shared (plan : Shared.Masks.Plan) :
    Palette.Pool.decode standardRows plan = Shared.decompress :=
  Palette.Pool.exact (builderValid .flat 16 pageWidths) plan

theorem pooled (l : Shared.Masks.Library) (xs : List Shared.Masks.Need) :
    Palette.Pool.cost (Palette.Pool.allocate standardRows l xs) ≤ 8*Shared.Masks.footprint l xs :=
  Palette.Pool.aggregate (guard .flat 16 pageWidths) l xs

theorem site (w : WordList) {k : Nat} (small : k < 65536) :
    Palette.Pool.used (Palette.indexed standardRows w k) ≤
      Palette.Pool.used (Palette.indexed (Palette.Pool.palette .flat) w k) := by
  simp only [Palette.Pool.used,Palette.indexed,List.toList_toArray,List.map_map]
  apply Shared.Masks.sumBound
  intro j _
  have low : (batch w k (j+4)).length < 65536 := by
    simp only [batch,List.length_map,List.length_range];omega
  exact Page.compare pageWidths .flat (by decide : 16 ≤ 256) low (j+4)

theorem standardCeiling (s : Standard) (ok : Palette.Pool.available s.dict.words 2048 .flat) :
    Palette.Pool.used (Palette.indexed standardRows s.dict.words 2048) ≤ 9440 :=
  Nat.le_trans (site _ (by decide : 2048 < 65536)) (Palette.Pool.ceiling s .flat ok)

end RCompress.Brotli.Snapshots.Page
