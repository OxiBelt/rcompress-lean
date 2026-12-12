import RCompress.Formats.Zstd.GroupStream

namespace RCompress.Experiments.BlockSwitch
open Zstd Group

def source : Bytes := [0,0,0,0,1,1,1,1,2,2,2,2,0,0,0,0]

def first (priced : Bool) := pick (engine (greedy 32 12) priced) noTracks source false

/- Repricing changes the kind of the selected block, so fixing one
    common history at the next boundary would give the wrong premise. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem differing :
    (first false).1.kind = 0 ∧ (first true).1.kind = 2 ∧
    (first false).2.repeats = initial ∧ (first true).2.repeats = ⟨12,1,1⟩ ∧
    (first false).1.bytes.length = 19 ∧ (first true).1.bytes.length = 18 := by
  decide +kernel

end RCompress.Experiments.BlockSwitch
