import RCompress.Formats.Brotli.Snapshots.Pages.FieldDirectory
import RCompress.Formats.Brotli.Snapshots.LocalLabels

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

structure Paged where
  labels : Index
  masks : Narrow.Segment

def compile (period : Nat) (book vs : List UInt64) : Option Paged :=
  (store period (ranks book vs)).map fun idx =>
    ⟨idx,compress (book.map UInt64.toNat)⟩

def Paged.bytes (p : Paged) := p.labels.bytes+p.masks.bytes.size

def Paged.get (p : Paged) (i : Nat) : Option UInt64 :=
  (p.labels.get i).map fun k => UInt64.ofNat (p.masks.get k)

variable {book vs : List UInt64} {idx : Paged} {p : Nat}

theorem available (ok : Represents book vs) (small : book.length ≤ 256)
    (size : vs.length < 65536) (pos : 0 < p) : ∃ a, compile p book vs = some a := by
  have low : ∀ i ∈ ranks book vs, i < 256 :=
    fun i h => Nat.lt_of_lt_of_le (live ok h) small
  obtain ⟨a,h⟩ := success pos low (by simpa [ranks])
  exact ⟨_,by rw [compile,h,Option.map_some]⟩

theorem valueAt {i : Nat} (lt : i < book.length) :
    UInt64.ofNat ((compress (book.map UInt64.toNat)).get i) = book[i] := by
  have h : i < (book.map UInt64.toNat).length := by simpa
  rw [Narrow.at_index h,List.getElem_map];simp

theorem readback (ok : Represents book vs) (h : compile p book vs = some idx) (i : Nat) :
    idx.get i = vs[i]? := by
  obtain ⟨a,packed,rfl⟩ := Option.map_eq_some_iff.mp h
  have direct := Palette.atIndex ok i
  simp only [Paged.get,Page.read packed]
  rw [←direct]
  cases hit : (ranks book vs)[i]? with
  | none => rfl
  | some k =>
    have lt := live ok (List.mem_of_getElem? hit)
    rw [Option.bind_some,Option.map_some,List.getElem?_eq_getElem lt,valueAt lt]

def bytesFor (p : Nat) (book vs : List UInt64) :=
  price p (ranks book vs) + charge (book.map UInt64.toNat)

theorem cost (h : compile p book vs = some idx) : idx.bytes = bytesFor p book vs := by
  obtain ⟨a,packed,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Paged.bytes,bytesFor,charge]
  simp only [exactCost packed,Narrow.length]

end RCompress.Brotli.Snapshots.Page
