import RCompress.Prefix.GrowTable
import RCompress.Core.NarrowValues

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire Narrow

abbrev Directory := Array (Array Segment)

def values {w : Nat} (xs : Array (BitVec w)) := xs.toList.map BitVec.toNat
def bandOf {w : Nat} (xs : Array (BitVec w)) := compress (values xs)
def table {w : Nat} (t : Table w) : Directory := t.map fun row => row.map bandOf

def lookup (data : Directory) (B j b x : Nat) : Nat :=
  if x ≤ 1 then x
  else if j = 9 then x
  else if j = 8 then ramp b x
  else
    let row := data[j]?.getD #[]
    let field := row[x-2]?.getD ⟨0,#[]⟩
    field.get (b-lo B j x)

variable {w B j b x i : Nat} {xs : Array (BitVec w)}

theorem stride (xs : Array (BitVec w)) : (bandOf xs).stride ≤ w := by
  apply Narrow.minimum.mpr
  intro n hit
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
  exact v.isLt

theorem field_eq (ok : i < xs.size) :
    (bandOf xs).get i = (xs[i]?.getD 0).toNat := by
  have idx : i < (values xs).length := by simp [values,ok]
  rw [bandOf,at_index idx,Array.getElem?_eq_getElem ok]
  simp [values]

theorem lookup_eq (cap : Covers B w) (level : j ≤ 9) (ok : Ready B j b x) :
    lookup (table (direct B w 8)) B j b x = price (9-j) b x := by
  rw [direct_eq cap,← Slice.lookup_eq cap level ok]
  unfold lookup Slice.lookup
  by_cases small : x ≤ 1
  · simp [small]
  by_cases early : j < 8
  · have high := limit cap.1 early ok
    have idx : x-2 < ceiling j-1 := by omega
    have slot := index (by omega : 0 < x) ok
    simp only [table,make,Array.getElem?_map,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range early,Option.map_some,Option.getD_some,makeRow,List.getElem?_range idx,
      show x-2+2 = x by omega,small,show j ≠ 9 by omega,show j ≠ 8 by omega,↓reduceIte]
    apply field_eq
    simpa [band] using slot
  · rcases show j = 8 ∨ j = 9 by omega with rfl|rfl <;> simp

theorem compressed (cap : Covers B w) :
    Correct B (lookup (table (direct B w 8)) B) :=
  ⟨cap.1,fun _ _ _ => lookup_eq cap⟩

end RCompress.PrefixCode.Threshold.Slice.Packed
