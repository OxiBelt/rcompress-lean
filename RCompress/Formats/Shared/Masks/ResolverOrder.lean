import RCompress.Formats.Shared.Masks.LegalPage
import RCompress.Formats.Brotli.Segmentation.PreparedStream

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

def attach (m : Tile.Layout) (s : Sources) (ps : List Page) : Installed :=
  ⟨s,Shelf.read m ps s.contexts⟩

theorem faithful {m : Tile.Layout} {s : Sources} {ps : List Page}
    (ok : Aligned m ps s.staticLists) :
    Faithful s (Shelf.read m ps s.contexts) := by
  intro ctx n id
  simp only [Shelf.read,Shelf.select,Sources.order]
  cases s.contexts with
  | none => exact first ok n id
  | some choices =>
    dsimp only
    cases choices[ctx]? with
    | none => rfl
    | some i =>
      have sel : s.staticLists[i]? = ps[i]?.map Page.dict := by rw [← ok.1,List.getElem?_map]
      simp only [Option.bind_eq_bind,Option.bind_some,sel]
      cases h : ps[i]? with
      | none => rfl
      | some p => exact first (move ok i h) n id

theorem preserves {m : Tile.Layout} {s : Sources} {ps : List Page}
    (ok : Aligned m ps s.staticLists) (ctx : ContextTables) (ext : Bool) :
    (attach m s ps).inflate ctx ext = Brotli.decode ctx s ext :=
  Installed.lawful _ (faithful ok) _ _

theorem within {m : Tile.Layout} {s : Sources} {ps : List Page}
    (ok : Aligned m ps s.staticLists) {ctx : ContextTables} {ext : Bool}
    {limit : Nat} {input output : Bytes} :
    (attach m s ps).inflate ctx ext limit input = some output ↔
      output.length ≤ limit ∧ Stream ctx s ext input output := by
  rw [preserves ok,Brotli.decode_iff]

end RCompress.Shared.Masks
