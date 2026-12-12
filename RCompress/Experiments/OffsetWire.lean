import RCompress.Algorithms.OffsetWire
import RCompress.Formats.Zstd.Section
import RCompress.Formats.Zstd.PlainEncode

namespace RCompress.Experiments.OffsetWire
open Zstd Seq

def seed : Bytes := [97,98,99,100,101,102,103,104]

def exampleSeq (k : Nat) (usePair : Bool) : List Sequence :=
  [⟨8,10,k⟩,⟨0,11,k⟩] ++ if usePair then [⟨0,3,k⟩,⟨0,2,k⟩] else [⟨0,1,k⟩,⟨0,10,k⟩]

/-- The raw literal header is 8 × 8. Four sequences follow. -/
def wrap (sectionBytes : Bytes) : Bytes :=
  let payload := [64] ++ seed ++ sectionBytes
  plainHeader.bytes ++ (Block.mk true 2 payload.length payload).bytes

def frame (k : Nat) (usePair : Bool) :=
  (standard (exampleSeq k usePair)).map wrap

def output (k : Nat) (usePair : Bool) :=
  execute ⟨131072,[],.rfc⟩ initial [] seed (8+4*k) (exampleSeq k usePair)

theorem chosen : rewrite initial (exampleSeq 12 false) = some (exampleSeq 12 true) := by
  decide +kernel

theorem same_result :
    output 12 false = output 12 true ∧
    (output 12 true).map (fun (xs,t) => (xs.length,t)) = some (56,⟨7,7,8⟩) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem frame_gain :
    (frame 12 false).map List.length = some 30 ∧
    (frame 12 true).map List.length = some 29 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rounded_tie :
    (frame 4 false).map List.length = some 29 ∧
    (frame 4 true).map List.length = some 29 := by
  decide +kernel

end RCompress.Experiments.OffsetWire
