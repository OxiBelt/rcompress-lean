import RCompress.Formats.Brotli.Reference.FullBindings

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

def firstSize := 2229248
def exclusiveSize := firstSize+769

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat}
  {out raw : Bytes}

theorem fileMinimum (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw) : firstSize ≤ raw.length := by
  have low := minimumPrefix h
  unfold firstSize
  by_cases small : raw.length < 2300000
  · have := prefixConsequence h encoded small
    omega
  omega

theorem priceAtFloor (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw) (eq : raw.length = firstSize) :
    file.lz.length = 2097241 ∧ wordCost file.tables = 131100 ∧
    recipeCost file.tables = 769 ∧ bindingCost file.tables = 130 ∧ id = 534773759 := by
  unfold firstSize at eq
  obtain ⟨field,spell,bytes⟩ := layout encoded
  have p := minimumPrefix h
  have price := overhead h encoded (by omega)
  have fee := mapFloor h.valid.2 (structureNear h (by omega)).1
  have var := Varint.shortest spell
  rw [needsFour p (by omega)] at var
  obtain ⟨_,_,len,good,reach,_⟩ := rawCapacity h
  have upper := limit n good
  have lower := h.far
  unfold address ordinaryMax at lower
  omega

theorem restrict (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw)
    (small : raw.length < exclusiveSize) :
    wordCost file.tables < 2*131100 ∧ recipeCost file.tables < 2*769 ∧
    ∀ d ∈ file.tables.dictionaries s, Selected file.tables d := by
  unfold exclusiveSize firstSize at small
  have p := minimumPrefix h
  have floor := overhead h encoded (by omega)
  have near : file.lz.length < 2097241+32768 := by omega
  exact ⟨by omega,by omega,fun _ mem =>
    sourced h.valid.2 h.low h.high mem (allFull h near _ mem)⟩

end Boundary

end RCompress.Brotli.Singleton
