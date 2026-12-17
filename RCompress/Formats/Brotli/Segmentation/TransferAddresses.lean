import RCompress.Formats.Brotli.Segmentation.MaskAddresses

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- The exit alphabet is compiled once. The dense value is never
    found by an ordinal search while processing a tile. -/
def rank (c : Nat) := exitBook.idxOf (Joint.paired (sample c))
def codes : Array UInt8 := ((List.range 625).map fun c => UInt8.ofNat (rank c)).toArray
def exits : Array UInt16 := (exitBook.map UInt16.ofNat).toArray

def lookupExit (c : Nat) : Option Nat := do
  let key ← codes[c]?
  let raw ← exits[key.toNat]?
  return raw.toNat

theorem sizes : codes.size = 625 ∧ exits.size = 235 := by
  simp [codes,exits,census.1]

theorem slot (c : Nat) : rank c < exitBook.length := by
  apply List.idxOf_lt_length_of_mem
  exact (attainable (f := Joint.paired) (fun _ h => exitEq h) _).mpr ⟨_,size c,rfl⟩

theorem readCode {c : Nat} (lo : c < 625) :
    codes[c]? = some (UInt8.ofNat (rank c)) := by
  rw [codes,List.getElem?_toArray,List.getElem?_map,List.getElem?_range lo]
  rfl

theorem byteValue (c : Nat) : (UInt8.ofNat (rank c)).toNat = rank c := by
  have le := slot c
  rw [census.1] at le
  rw [UInt8.toNat_ofNat']
  omega

theorem original {c : Nat} (lo : c < 625) :
    lookupExit c = some (Joint.paired (sample c)) := by
  have h : (exitBook)[rank c]? = some (Joint.paired (sample c)) :=
    (List.getElem?_eq_getElem (slot c)).trans (congrArg some (List.getElem_idxOf (slot c)))
  have limit : Joint.paired (sample c) < 6912 := Joint.size (Joint.admissible _)
  simp only [lookupExit,readCode lo,Option.bind_eq_bind,Option.bind_some,byteValue,
    exits,List.getElem?_toArray,List.getElem?_map,h,Option.map_some,UInt16.toNat_ofNat',
    Option.pure_def]
  exact congrArg some (Nat.mod_eq_of_lt (Nat.lt_trans limit (by decide : 6912 < 2^16)))

theorem transfer {xs : Bytes} (len : xs.length = 4) :
    lookupExit (code xs) = some (Joint.paired xs) := by
  rw [original (small xs),exitEq len]

end Tile

end RCompress.Brotli.Segment
