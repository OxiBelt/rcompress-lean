import RCompress.Formats.Brotli.Snapshots.Pages.SampleWindows
import RCompress.Formats.Brotli.Snapshots.PaletteRead

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

def Index.localWidth (a : Index) (i : Nat) := entry a.records (i/a.period) / 65536

def Index.span (a : Index) (i : Nat) :=
  let w := a.localWidth i
  IndexBits.needed (w*(i%a.period)) w

theorem alignedStart (start stride index : Nat) :
    IndexBits.needed (8*start+stride*index) stride = IndexBits.needed (stride*index) stride := by
  unfold IndexBits.needed
  omega

variable {p : Nat} {xs : List Nat} {a : Index} {i : Nat}

theorem localValue (ok : store p xs = some a) (hi : i < xs.length) :
    a.localWidth i = Narrow.width (chunk xs.toArray p (i/p)) := by
  obtain ⟨_,e,_,h⟩ := Page.split ok
  rw [Index.localWidth,e]
  have hit : (slabs p xs)[i/p]? = some (compress (chunk xs.toArray p (i/p))) := by
    rw [slabs,List.getElem?_map,atPage (valid hi p)];rfl
  exact stride h hit

theorem noWider (ok : store p xs = some a) (hi : i < xs.length) :
    a.localWidth i ≤ Narrow.width xs := by
  have page := List.mem_of_getElem? (atPage (valid hi p))
  rw [localValue ok hi]
  exact Narrow.minimum.mpr fun x mem => Narrow.fits (inherited (Page.split ok).1 page mem)

theorem atMostTwo (ok : store p xs = some a) (hi : i < xs.length)
    (few : ∀ x ∈ xs, x < 16) :
    a.span i ≤ 2 ∧ (a.span i = 0 ↔ a.localWidth i = 0) := by
  have w := Nat.le_trans (noWider ok hi)
    (show Narrow.width xs ≤ 4 from Narrow.minimum.mpr few)
  rw [Index.span,Palette.traffic w]
  split
  · omega
  · split <;> omega

end RCompress.Brotli.Snapshots.Page
