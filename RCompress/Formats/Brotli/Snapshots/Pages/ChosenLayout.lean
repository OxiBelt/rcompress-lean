import RCompress.Formats.Brotli.Snapshots.Pages.PageSelection
import RCompress.Formats.Brotli.Snapshots.Pages.GroupedRow

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

/-- A uniform unpaged row and the indexed form expose the same
    optional mask interface. -/
inductive Packed where
  | plain (count : Nat) (ids representatives : Narrow.Segment)
  | paged (row : Paged)

def Packed.bytes : Packed → Nat
  | .plain _ a b => a.bytes.size + b.bytes.size
  | .paged p => p.bytes

def Packed.load (row : Packed) (i : Nat) :=
  match row with
  | .plain count ids masks =>
    if i < count then some (UInt64.ofNat (masks.get (ids.get i))) else none
  | .paged p => p.get i

def realize (period : Nat) (book vs : List UInt64) :=
  if period = 0 then some (Packed.plain vs.length
    (compress (ranks book vs)) (compress (book.map UInt64.toNat)))
  else (Page.compile period book vs).map Packed.paged

variable {book vs : List UInt64} {row : Packed} {p : Nat}

theorem ready (ok : Represents book vs) (cap : book.length ≤ 256)
    (small : vs.length < 65536) (p : Nat) : ∃ a, realize p book vs = some a := by
  rw [realize]
  split
  · exact ⟨_,rfl⟩
  next nonzero =>
    obtain ⟨a,h⟩ := available ok cap small (Nat.pos_of_ne_zero nonzero)
    exact ⟨.paged a,by rw [h];rfl⟩

theorem trueCost (got : realize p book vs = some row) :
    row.bytes = fee p (ranks book vs) + Page.charge (book.map UInt64.toNat) := by
  rw [realize] at got
  rw [fee]
  split at got
  next eq =>
    cases got
    rw [ite_eq_left eq,Packed.bytes,Narrow.length,Narrow.length]
    rfl
  next ne =>
    obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp got
    rw [ite_eq_right ne,Packed.bytes,cost h,bytesFor]

theorem decoded (ok : Represents book vs) (got : realize p book vs = some row)
    (i : Nat) : row.load i = vs[i]? := by
  rw [realize] at got
  split at got
  · cases got
    rw [Packed.load]
    split
    next h =>
      have iok : i < (ranks book vs).length := by simpa [ranks]
      have j := live ok (List.getElem_mem iok)
      have correct := Palette.atIndex ok i
      rw [List.getElem?_eq_getElem iok,Option.bind_some,List.getElem?_eq_getElem j] at correct
      rw [Narrow.at_index iok,valueAt j,correct]
    next h => exact (List.getElem?_eq_none (Nat.le_of_not_gt h)).symm
  · obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp got
    exact Page.readback ok h _

end RCompress.Brotli.Snapshots.Page
