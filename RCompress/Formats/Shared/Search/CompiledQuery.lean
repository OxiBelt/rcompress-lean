import RCompress.Formats.Shared.Search.OrderedSearch
import RCompress.Formats.Brotli.Reference.ReferenceMinimum

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

open Brotli.Singleton

structure OptionID where
  base : Nat
  id : Nat
  deriving DecidableEq, BEq, Repr

abbrev Books := List (Nat × List Shelf)

def sources (s : Standard) (f : Shared.File) := ((f.compile s).order 0).getD []

def prepareBooks (rule : Policy) (s : Standard) (f : Shared.File) : Books :=
  let ds := sources s f
  bases.map fun n => (n,ordered rule ds n)

def options (books : Books) (out : Bytes) : List OptionID :=
  books.filterMap fun e => (first out e.2).map fun i => ⟨e.1,i⟩

variable {s : Standard} {f : Shared.File} {large : Bool} {n i : Nat} {out : Bytes}

theorem good (s : Standard) (ok : f.Valid large) :
    (f.compile s).order 0 = some (sources s f) ∧
    (sources s f).length ≤ 64 ∧ ∀ d ∈ sources s f, wellFormed d := by
  obtain ⟨ds,h,_,le,v⟩ := Shared.File.compiled_valid (s := s) ok (by decide : 0 < 64)
  simp only [sources,h,Option.getD_some]
  exact ⟨trivial,le,v⟩

theorem row (s : Standard) (ok : f.Valid large) (rule : Policy)
    (valid : n ∈ bases) (out : Bytes) :
    Minimum (first out (ordered rule (sources s f) n))
      (fun i => SourceHit s large f n i out) := by
  obtain ⟨order,_,well⟩ := good s ok
  obtain ⟨low,high⟩ := admissible.mp valid
  intro k
  rw [orderedMinimum rule well n out k]
  constructor
  · rintro ⟨i,h,le⟩
    exact ⟨i,⟨ok,low,high,_,order,h⟩,le⟩
  · rintro ⟨i,⟨_,_,_,ds,e,h⟩,le⟩
    rw [order] at e
    cases e
    exact ⟨_,h,le⟩

theorem offered (rule : Policy) :
    OptionID.mk n i ∈ options (prepareBooks rule s f) out ↔
      n ∈ bases ∧ first out (ordered rule (sources s f) n) = some i := by
  simp [options,prepareBooks,List.mem_filterMap,Option.map_eq_some_iff]

theorem canonical (ok : f.Valid large) {rule : Policy} {a : OptionID}
    (mem : a ∈ options (prepareBooks rule s f) out) :
    SourceHit s large f a.base a.id out ∧
    ∀ j, SourceHit s large f a.base j out → a.id ≤ j := by
  obtain ⟨base,hit⟩ := (offered rule).mp mem
  exact (row s ok rule base out).exact hit

theorem earlier (rule : Policy) (hit : SourceHit s large f n i out) :
    ∃ j ≤ i, OptionID.mk n j ∈ options (prepareBooks rule s f) out := by
  have base : n ∈ bases := admissible.mpr ⟨hit.low,hit.high⟩
  have h := row s hit.valid rule base out i
  obtain ⟨j,eq,le⟩ := h.mpr ⟨i,hit,Nat.le_refl _⟩
  exact ⟨j,le,(offered rule).mpr ⟨base,eq⟩⟩

theorem candidatesBound (rule : Policy) (s : Standard) (f : Shared.File) (out : Bytes) :
    (options (prepareBooks rule s f) out).length ≤ 28 := by
  rw [options]
  apply Nat.le_trans (List.length_filterMap_le _ _)
  simp [prepareBooks,bases]

theorem dictionaryBound (s : Standard) (ok : f.Valid large) (out : Bytes) :
    work fewer (sources s f) out ≤ 16320 := by
  obtain ⟨_,len,well⟩ := good s ok
  exact Nat.le_trans (workBound well out) (by omega)

end Length

end RCompress.Shared.Search
