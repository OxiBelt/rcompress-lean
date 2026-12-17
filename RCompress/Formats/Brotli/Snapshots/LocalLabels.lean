import RCompress.Formats.Brotli.Snapshots.ObservedMasks

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

def Represents (book vs : List UInt64) := book.Nodup ∧ ∀ x, x ∈ book ↔ x ∈ vs

def ranks (book vs : List UInt64) := vs.map book.idxOf

theorem canonical (vs : List UInt64) : Represents (support vs) vs :=
  ⟨distinct _,fun _ => List.mem_eraseDups⟩

variable {book vs : List UInt64}

theorem live (ok : Represents book vs) {k : Nat} (mem : k ∈ ranks book vs) :
    k < book.length := by
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact List.idxOf_lt_length_of_mem ((ok.2 x).mpr h)

theorem onto (ok : Represents book vs) (k : Nat) :
    k ∈ ranks book vs ↔ k < book.length := by
  refine ⟨live ok,?_⟩
  intro h
  exact List.mem_map.mpr ⟨book[k],(ok.2 _).mp (List.getElem_mem _),ok.1.idxOf_getElem _ h⟩

theorem sizeEq (ok : Represents book vs) :
    book.length = (support vs).length := by
  apply Nat.le_antisymm
  · exact ok.1.length_le_of_subset fun x mem => coverage vs ((ok.2 x).mp mem)
  · exact smallest vs book fun x mem => (ok.2 x).mpr mem

theorem read (ok : Represents book vs) {x : UInt64} (h : x ∈ vs) :
    book[book.idxOf x]? = some x := by
  have lt := List.idxOf_lt_length_of_mem ((ok.2 x).mpr h)
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]

theorem atIndex (ok : Represents book vs) (i : Nat) :
    (ranks book vs)[i]?.bind (fun k => book[k]?) = vs[i]? := by
  rw [ranks,List.getElem?_map]
  cases h : vs[i]? with
  | none => rfl
  | some x => exact read ok (List.mem_of_getElem? h)

theorem sameIndex (ok : Represents book vs) {x y : UInt64} (a : x ∈ vs) (b : y ∈ vs) :
    book.idxOf x = book.idxOf y ↔ x = y := by
  constructor
  · intro eq
    have p := read ok a
    rw [eq,read ok b] at p
    exact (Option.some.inj p).symm
  · intro eq;rw [eq]

end Palette

end RCompress.Brotli.Snapshots
