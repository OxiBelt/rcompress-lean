import RCompress.Formats.Brotli.Segmentation.WholeWordFlags
import RCompress.Formats.Brotli.Segmentation.SinglePassCalls

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

open Lane.Pieces

/-- Consume only original payload bytes. The lookup may have inspected
    a canonical padded tile to form marks. -/
def execute (op : Rewrite) (every : Bool) (xs : Bytes) (marks : List Bool) :=
  let bits := marks.toArray
  match op with
  | .ferment =>
    let widths := (xs.map Rewrite.ferment.unit).toArray
    xs.zipIdx.map fun (x,i) => Pieces.update every bits widths i x
  | .shift p =>
    let rows := (Pieces.stage (.shift p) every true xs marks).toArray
    List.ofFn fun i : Fin xs.length => (Pieces.read rows bits i.val).getD 0

theorem sameEngine (op : Rewrite) (every : Bool) (xs : Bytes) :
    execute op every xs (flags op 0 xs) = applyUnits op every xs := by
  rw [← Lane.maskEq op xs (widthPos op)]
  cases op with
  | ferment => exact patchEq every xs
  | shift n => exact Pieces.same (.shift n) every xs

def tiled (layout : Layout) : Engine :=
  fun op every xs => execute op every xs (mask layout op 0 xs)

def hybrid (layout : Layout) : Engine := fun op every xs =>
  if every then tiled layout op true xs else leading op xs

theorem corrected (layout : Layout) : Correct (tiled layout) := by
  intro op every xs
  rw [tiled,maskEq layout op xs (widthPos op),sameEngine]

theorem bypass (layout : Layout) : Correct (hybrid layout) := by
  intro op every xs
  cases every <;> simp [hybrid,leadingEq,corrected layout _ _ _]

theorem extentAndFlatten (layout : Layout) (op : Rewrite) (xs : Bytes) :
    (tiled layout op true xs).length = xs.length ∧
    (Lane.Pieces.stage op true true xs (mask layout op 0 xs)).flatten = applyUnits op true xs := by
  rw [corrected layout _ _ _,units_length,maskEq layout op xs (widthPos op),← columns,Pieces.ordered]
  exact ⟨rfl,rfl⟩

end Tile

end RCompress.Brotli.Segment
