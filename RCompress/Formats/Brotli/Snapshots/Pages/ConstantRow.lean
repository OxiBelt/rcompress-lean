import RCompress.Formats.Brotli.Snapshots.Pages.PageFootprint

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

theorem zeroWidth (xs : List Nat) :
    Narrow.width xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  rw [←Nat.le_zero,Narrow.minimum]
  simp

theorem zeroLabels (v : UInt64) (book vs : List UInt64) :
    Narrow.width (Palette.ranks (v::book) vs) = 0 ↔ ∀ x ∈ vs, x = v := by
  rw [zeroWidth,Palette.ranks,List.forall_mem_map]
  have h (x : UInt64) : (v::book).idxOf x = 0 ↔ x = v := by
    rw [List.idxOf_cons]
    by_cases e : v = x
    · subst x;simp
    · simp [beq_eq_false_iff_ne.mpr e,Ne.symm e]
  simp only [h]

theorem zeroPage {p i : Nat} {v : UInt64} {book vs : List UInt64} {a : Index}
    (ok : store p (Palette.ranks (v::book) vs) = some a) (live : i < vs.length) :
    a.localWidth i = 0 ↔ ∀ x ∈ (vs.drop (p*(i/p))).take p, x = v := by
  rw [localValue ok (by simpa [Palette.ranks]),view]
  simp only [Palette.ranks,←List.map_drop,←List.map_take]
  exact zeroLabels ..

/-- A zero-width page selects entry zero without reading a label. -/
def Index.early (a : Index) (i : Nat) :=
  if i < a.count then
    if a.localWidth i = 0 then some 0 else a.get i
  else none

theorem quickEq (a : Index) (i : Nat) : a.early i = a.get i := by
  rw [Index.early]
  split
  next h =>
    split
    next eq =>
      simp only [Index.localWidth,entry] at eq
      simp only [Index.get,h,↓reduceIte,Narrow.Flat.lookup,eq]
      simp [IndexBits.fetch,Nat.mod_one]
    next => rfl
  next h => simp [Index.get,h]

end RCompress.Brotli.Snapshots.Page
