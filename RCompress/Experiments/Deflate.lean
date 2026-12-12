import RCompress.Formats.Deflate.Single
import RCompress.Experiments.Binary

namespace RCompress.Experiments
open LZ Deflate

/-- RFC 1951 fixed prices, three header bits and seven terminator bits.
    All alignments are included in the serialized byte comparisons. -/
theorem fixed_trap :
    fixedBits (greedy limits [] trap) = 70 ∧
    fixedBits (best limits [] trap fixedBits) = 62 ∧
    greedyFixed [] trap = [99,96,96,96,4,98,6,6,0] ∧
    optimalFixed [] trap = [99,96,96,96,100,0,1,0] := by
  decide +kernel

theorem fixed_trap_lower {xs : Bytes} (valid : FixedStream [] trap xs) : 8 ≤ xs.length := by
  have le := optimalFixed_min valid
  rw [fixed_trap.2.2.2] at le
  exact le

end RCompress.Experiments
