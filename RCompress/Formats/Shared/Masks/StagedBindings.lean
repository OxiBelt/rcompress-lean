import RCompress.Formats.Shared.Masks.SourcePool

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

def entry (l : Library) (p : Pool) (b : Binding) : Page :=
  ⟨l.dict b,(p[l.key b]?).getD blank⟩

def pages (m : Tile.Layout) (l : Library) (xs : List Need) (bs : List Binding) :=
  let p := allocate m l xs
  bs.map (entry l p)

theorem equivalent (m : Tile.Layout) (l : Library) (xs : List Need) (b : Binding) :
    entry l (allocate m l xs) b = Page.make m (demand xs (l.key b)) (l.dict b) := by
  rw [entry,readPool m l xs (l.keyBound b),l.same,Option.getD_some]
  rfl

theorem projection (m : Tile.Layout) (l : Library) (xs : List Need) (bs : List Binding) :
    (pages m l xs bs).map Page.dict = bs.map l.dict := by
  simp [pages,List.map_map,Function.comp_def,entry]

theorem agreement (m : Tile.Layout) (l : Library) (xs : List Need) (bs : List Binding) :
    Aligned m (pages m l xs bs) (bs.map l.dict) := by
  refine ⟨projection ..,?_⟩
  intro p h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  rw [equivalent]
  exact prepared _ _ _

theorem aligned (m : Tile.Layout) (s : Standard) (t : Tables) (xs : List Need) :
    Aligned m (pages m (library s t) xs t.map.pairs) (t.dictionaries s) :=
  agreement m (library s t) xs t.map.pairs

theorem sharedRows {l : Library} (p : Pool) (b c : Binding) (same : l.key b = l.key c) :
    (entry l p b).masks = (entry l p c).masks := by simp [entry,same]

/-- A policy can name positions separately even when both selectors repeat. -/
abbrev Policy := Nat → Binding → Nat

def requests (l : Library) (policy : Policy) (bs : List Binding) :=
  bs.zipIdx.map fun (b,i) => Need.mk (l.key b) (policy i b)

theorem requestSize (l : Library) (policy : Policy) (bs : List Binding) :
    (requests l policy bs).length = bs.length := by simp [requests]

theorem enough (l : Library) (policy : Policy) {bs : List Binding} {b : Binding} {i : Nat}
    (hit : bs[i]? = some b) : policy i b ≤ demand (requests l policy bs) (l.key b) := by
  apply includes (x := ⟨l.key b,policy i b⟩)
  exact List.mem_map.mpr ⟨(b,i),List.mem_zipIdx_iff_getElem?.mpr hit,rfl⟩

end RCompress.Shared.Masks
