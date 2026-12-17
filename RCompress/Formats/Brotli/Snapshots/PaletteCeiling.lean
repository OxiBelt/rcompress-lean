import RCompress.Formats.Shared.Masks.CoverLowerBound
import RCompress.Formats.Brotli.Snapshots.PooledCharge
import RCompress.Formats.Brotli.Snapshots.EarlyStop

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Pool
open Shared Shared.Masks

def budget (words : Nat) := min (8*words) ((words+1)/2+128)

def available (w : WordList) (cap : Nat) (m : Tile.Layout) :=
  ∀ j, j < 28 → (support (labels m (batch w cap (j+4)))).length ≤ 16

def palette (m : Tile.Layout) := guarded m 16 (fun _ => .compact)

theorem rowCost (n : Nat) (ws : List Bytes) (m : Tile.Layout)
    (fit : (support (labels m ws)).length ≤ 16) :
    (palette m n ws).payload ≤ budget ws.length := by
  have yes : Online.build 16 (labels m ws) ≠ none := by
    exact fun h => (Nat.not_lt.mpr fit) ((Online.failed ..).mp h)
  obtain ⟨s,h⟩ := Option.ne_none_iff_exists'.mp yes
  have small := (capacity16 h (Nat.le_refl 16)).2
  rw [labels,List.length_map] at small
  simp only [palette,Palette.charge,prepare,localize,h,↓reduceIte,Storage.bytes,budget]
  omega

def limit (ds : List Nat) (cap : Nat) :=
  ((List.range 28).map fun j => budget (min cap (population ds (j+4)))).sum

theorem total {w : WordList} {cap : Nat} {m : Tile.Layout} (ok : available w cap m) :
    used (indexed (palette m) w cap) ≤ limit w.depths cap := by
  simp only [used,indexed,List.toList_toArray,List.map_map,limit]
  apply Shared.Masks.sumBound
  intro j h
  have small := rowCost (j+4) _ m (ok j h)
  simpa only [Function.comp_apply,batch,List.length_map,List.length_range] using small

theorem ceiling (s : Standard) (m : Tile.Layout) (ok : available s.dict.words 2048 m) :
    used (indexed (palette m) s.dict.words 2048) ≤ 9440 := by
  have h : limit depths 2048 = 9440 := by decide +kernel
  rw [←h]
  exact total ok

end Pool

end Palette

end RCompress.Brotli.Snapshots
