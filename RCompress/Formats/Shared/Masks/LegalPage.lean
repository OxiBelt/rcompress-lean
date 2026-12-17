import RCompress.Formats.Brotli.Segmentation.CompleteTable

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

/-- Each binding may select a different cap. Logical order and
    transform multiplicity remain those of the original dictionaries. -/
def Legal (m : Tile.Layout) (p : Tile.Page) := ∃ limit, p = Page.make m limit p.dict

def Aligned (m : Tile.Layout) (ps : List Page) (ds : List Dictionary) :=
  ps.map Page.dict = ds ∧ ∀ p ∈ ps, Legal m p

variable {m : Tile.Layout} {ps : List Page} {ds : List Dictionary}

theorem prepared (m : Tile.Layout) (k : Nat) (d : Dictionary) :
    Legal m (Page.make m k d) := ⟨k,rfl⟩

theorem answer {p : Page} (h : Legal m p) (n i : Nat) :
    Page.get m p n i = p.dict.get n i := by
  obtain ⟨k,eq⟩ := h
  exact (congrArg (fun x => Page.get m x n i) eq).trans (Page.getEq m k p.dict n i)

theorem first (ok : Aligned m ps ds) (n i : Nat) :
    Shelf.seek m n ps i = Brotli.lookup n ds i := by
  obtain ⟨rfl,good⟩ := ok
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    have rest : ∀ x ∈ ps, Legal m x := fun x h => good x (List.mem_cons_of_mem _ h)
    simp only [Shelf.seek,List.map_cons,Brotli.lookup,answer (good p List.mem_cons_self),ih (i - p.dict.capacity n) rest]

theorem move (ok : Aligned m ps ds) (i : Nat) {p : Page} (valid : ps[i]? = some p) :
    Aligned m (p :: ps.eraseIdx i) (p.dict :: ds.eraseIdx i) := by
  obtain ⟨rfl,good⟩ := ok
  constructor
  · simp [Brotli.Singleton.Boundary.Context.erase_map]
  · intro x h
    apply good
    have hit := List.getElem?_eq_some_iff.mp valid
    obtain ⟨lt,rfl⟩ := hit
    exact (Shared.remove_front ps i lt).mem_iff.mp h

end RCompress.Shared.Masks
