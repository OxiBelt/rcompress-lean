import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Shared.Masks.SourcePool

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Pool
open Shared Shared.Masks

abbrev Bank := Array RowBank
abbrev Collection := Array Bank

def empty (f : Builder) : Bank :=
  ((List.range 28).map (fun i => f (i+4) [])).toArray

theorem unrequested (f : Builder) (w : WordList) : indexed f w 0 = empty f := by
  simp [indexed,empty,batch]

/-- A single immutable array per word key. Only requested names
    trigger any classification of source bytes. -/
@[noinline] def allocate (f : Builder) (l : Library) (xs : List Need) : Collection :=
  let caps := capacities l.count xs
  let zero := empty f
  (Array.range l.count).map fun i =>
    let k := caps[i]?.getD 0
    if k = 0 then zero else indexed f (l.fetch i) k

theorem dimension (f : Builder) (l : Library) (xs : List Need) :
    (allocate f l xs).size = l.count := by simp [allocate]

theorem view (f : Builder) (l : Library) (xs : List Need) :
    (allocate f l xs).toList =
      (List.range l.count).map fun i => indexed f (l.fetch i) (demand xs i) := by
  simp only [allocate,Array.toList_map,Array.toList_range]
  apply List.map_congr_left
  intro i hi
  rw [cap xs (List.mem_range.mp hi),Option.getD_some]
  by_cases h : demand xs i = 0 <;> simp [h,unrequested]

theorem defined (f : Builder) (l : Library) (xs : List Need) {i : Nat} (h : i < l.count) :
    (allocate f l xs)[i]? = some (indexed f (l.fetch i) (demand xs i)) := by
  rw [←Array.getElem?_toList,view,List.getElem?_map,List.getElem?_range h]
  rfl

theorem sharedAt (f : Builder) (l : Library) (xs : List Need) (b : Binding) :
    (allocate f l xs)[l.key b]? =
      some (indexed f (l.dict b).words (demand xs (l.key b))) := by
  rw [defined _ _ _ (l.keyBound b),l.same]

end Pool

end Palette

end RCompress.Brotli.Snapshots
