import RCompress.Formats.Deflate.Coupled.NibbleDelta

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def synth (a : Window) := (tier a).bank ++ little (tier a).row (suffixWord a.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem bitExact : ∀ a : Window, ((model a).lead true).drop (8*(tier a).shared) =
    Wire.low (8*(tier a).row) (suffixWord a.val) := by decide +kernel

theorem exactTail (a : Window) :
    tail a = little (tier a).row (suffixWord a.val) := by
  apply unpack_injective
  rw [tail,unpackDrop,lead,unpack_pack,align_already (by rw [leadLen];omega),
    unpack_little,bitExact]

theorem correct (a : Window) : synth a = lead a := by
  rw [synth,← exactTail,project]

end RCompress.Deflate.Coupled.Nibble
