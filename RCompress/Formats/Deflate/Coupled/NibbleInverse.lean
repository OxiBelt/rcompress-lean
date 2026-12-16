import RCompress.Formats.Deflate.Coupled.NibbleSeeds

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

namespace Packed

def width (t : Tier) := t.bytes-(location t).2

def direct (a : Window) :=
  front (tier a) ++ bytes (width (tier a)) (valueAt a)

def calculated (a : Window) :=
  front (tier a) ++ bytes (width (tier a)) (suffixWord a.val)

theorem direct_eq (a : Window) : direct a = calculated a := by
  rw [direct,calculated,matchValue]

set_option maxHeartbeats 1500000 in
theorem byteWord : ∀ a : Window,
    let n := width (tier a)
    let x := suffixWord a.val
    value (unpack (bytes n x)) = x := by decide +kernel

theorem calculated_eq (a : Window) : calculated a = lead a := by
  have h : LEField (width (tier a)) (suffixWord a.val)
      (bytes (width (tier a)) (suffixWord a.val)) :=
    ⟨by simp [bytes],byteWord a⟩
  rw [calculated,(leField_iff.mp h).2,banks,width,(bounds _).2,← exactTail,project]

theorem fast (a : Window) : direct a = lead a := (direct_eq a).trans (calculated_eq a)

end Packed

end RCompress.Deflate.Coupled.Nibble
