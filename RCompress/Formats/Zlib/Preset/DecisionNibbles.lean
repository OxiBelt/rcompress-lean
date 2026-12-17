import RCompress.Formats.Zlib.Preset.SignatureMinimum

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

abbrev Code := Fin 11

def classify (d e : Bytes) : Code := ⟨tag d e,size d e⟩

def pack (x y : Code) := UInt8.ofNat (x.val+16*y.val)

def unpack (w : UInt8) : Option (Code × Code) :=
  if h : w.toNat%16 < 11 ∧ w.toNat/16 < 11 then
    some (⟨_,h.1⟩,⟨_,h.2⟩)
  else none

theorem roundtrip (x y : Code) : unpack (pack x y) = some (x,y) := by
  have lo := x.isLt
  have hi := y.isLt
  have eq : (pack x y).toNat = x.val+16*y.val := by
    rw [pack,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : x.val+16*y.val < 2^8)]
  rw [unpack]
  split
  · apply congrArg some
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  next => omega

theorem canonical {w : UInt8} {x y : Code} :
    unpack w = some (x,y) ↔ w = pack x y := by
  constructor
  · intro hit
    rw [unpack] at hit
    split at hit
    · cases hit
      rw [pack]
      simp only
      rw [Nat.mod_add_div,UInt8.ofNat_toNat]
    next => contradiction
  · rintro rfl;exact roundtrip ..

theorem exactCount :
    ((List.range 256).filter fun i => (unpack (UInt8.ofNat i)).isSome).length = 121 :=
  by decide +kernel

end Signature

end RCompress.Zlib.Preset
