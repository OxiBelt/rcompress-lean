import RCompress.Formats.Deflate.Coupled.NibblePalette

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem interpreted : ∀ a : Window,
    Script.applyRuns (tier a).meta none (commands a) = some (widths a++[0]) ∧
    Script.price (tier a).meta (commands a) = (tier a).charge := by decide +kernel

theorem applied (a : Window) :
    Widths (tier a).meta.alphabet none (widths a++[0])
      (Script.write (tier a).meta (commands a)) :=
  Script.applies (interpreted a).1

theorem leadSize (a : Window) : 3+(fields a).length = 8*(tier a).bytes := by
  rw [fields,List.length_append,Script.priced,(interpreted a).2,Tier.total]

theorem dimensions (a : Window) :
    (widths a).length = 257 ∧ (tier a).meta.literals = 257 ∧ (tier a).meta.distances = 1 := by
  refine ⟨?_,rfl,rfl⟩
  simp [widths]
  omega

end RCompress.Deflate.Coupled.Nibble
