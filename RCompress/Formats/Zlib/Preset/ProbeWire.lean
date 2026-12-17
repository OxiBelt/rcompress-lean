import RCompress.Formats.Zlib.Preset.ExposedHistory

import RCompress.Formats.Deflate.CreditWire

namespace RCompress.Zlib.Preset
open Wire LZ

open Deflate

/-- One fixed block with the shortest permitted match. The selected
    history position appears as the first output byte. -/
def probe (i : Nat) := serializeFixed [.copy (i+1) 3]

variable {i w : Nat} {h out : Bytes} {rule : Dynamic.Rule}

theorem expands (hit : i < h.length) (small : i < w) (limit : w ≤ 32768) :
    Expands (Fused.policy w) h [.copy (i+1) 3] (periodic h (i+1) 3) := by
  have leg : Range (Fused.policy w) (i+1) 3 := by simp [Range,Fused.policy];omega
  have first : Step (Fused.policy w) h (.copy (i+1) 3) (periodic h (i+1) 3) :=
    ⟨leg,periodic_length,periodic_spec (Nat.succ_pos _) hit⟩
  simpa using Expands.cons first (.nil _)

theorem spelled (rule : Dynamic.Rule) (bounded : i < 32768) :
    Context.Spells rule (probe i) [.copy (i+1) 3] := by
  let ts := [Token.copy (i+1) 3]
  let h : Bytes := List.replicate (i+1) 0
  have enough : i < h.length := by simp [h]
  have ok : Expands limits h ts (periodic h (i+1) 3) := expands enough bounded (Nat.le_refl _)
  let bits := fixedBlock true ts
  have b : Live.UnitBlock rule 0 true ts bits :=
    .fixed (body_encoding.mpr ⟨fixed_ready ok,rfl⟩)
  have endBlock : Live.Path rule (0+bits.length) (Live.finish true) [] [] :=
    Live.ended.mpr ⟨rfl,rfl⟩
  refine ⟨bits,List.replicate (padding bits.length) false,?_,?_,?_⟩
  · simpa [ts] using b.then_path endBlock
  · rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
  · rw [probe,serializeFixed,unpack_pack];rfl

theorem exact (bounded : i < 32768) :
    Deflate.Stream rule w h out (probe i) ↔
      Step (Fused.policy w) h (.copy (i+1) 3) out := by
  rw [(spelled rule bounded).output,expands_cons]
  simp

theorem cost (i : Nat) :
    (probe i).length = (fixedPrice (.copy (i+1) 3)+17)/8 := by
  rw [probe,serialized_size]
  rfl

theorem length (bound : i < 32768) : 3 ≤ (probe i).length ∧ (probe i).length ≤ 5 := by
  have a := fixed_ordered 1 (i+1) 3 (by decide) (by omega) ⟨bound,by decide,by decide,by decide⟩
  have b := fixed_ordered (i+1) 32768 3 (Nat.succ_pos _) bound (by decide)
  rw [show fixedPrice (.copy 1 3) = 12 by decide +kernel] at a
  rw [show fixedPrice (.copy 32768 3) = 25 by decide +kernel] at b
  rw [cost]
  omega

end RCompress.Zlib.Preset
