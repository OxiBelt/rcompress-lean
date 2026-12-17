import RCompress.Formats.Brotli.Snapshots.Pages.RelativeOffset

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

structure Fields where
  units : Nat
  count : Nat
  index : Narrow.Segment
  data : Array UInt8

def build (u : Nat) (xs : List Nat) : Fields :=
  let ss := slabs (8*u) xs
  ⟨u,xs.length,compress (marks (ss.map Narrow.Segment.stride)),(Narrow.join ss).toArray⟩

def Fields.readHeader (a : Fields) (j : Nat) : Nat × Nat :=
  let prev := point a.index j
  (a.units*prev,point a.index (j+1)-prev)

theorem strides (p : Nat) (xs : List Nat) :
    (slabs p xs).map Narrow.Segment.stride = widths p xs := by
  simp [slabs,widths,List.map_map,Function.comp_def,compress]

theorem indexOf (u : Nat) (xs : List Nat) :
    (build u xs).index = compress (marks (widths (8*u) xs)) := by rw [build,strides]

theorem header {u : Nat} (pos : 0 < u) {xs : List Nat} {j : Nat}
    (h : j < amount (8*u) xs.length) :
    (build u xs).readHeader j =
      ((Narrow.join ((slabs (8*u) xs).take j)).length,
        Narrow.width (chunk xs.toArray (8*u) j)) := by
  have live : j < (widths (8*u) xs).length := by rwa [extent]
  have v := atPage h
  have here : (widths (8*u) xs)[j] =
      Narrow.width (chunk xs.toArray (8*u) j) := by
    have eq : (widths (8*u) xs)[j]? = some (Narrow.width (chunk xs.toArray (8*u) j)) := by
      rw [widths,List.getElem?_map,v];rfl
    exact Option.some.inj ((List.getElem?_eq_getElem live).symm.trans eq)
  rw [Fields.readHeader,indexOf,delta live,access (Nat.le_of_lt live),here,address pos h]
  rfl

theorem measured (u : Nat) (xs : List Nat) :
    (build u xs).data.size = ((splitRows (8*u) xs).map Page.charge).sum ∧
    (build u xs).index.bytes.size =
      (Narrow.space (widths (8*u) xs).sum*amount (8*u) xs.length+7)/8 := by
  constructor
  · rw [build,List.size_toArray,slabs,payload]
  · rw [indexOf,retained,extent]

end Ends

end RCompress.Brotli.Snapshots.Page
