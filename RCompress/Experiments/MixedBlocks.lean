import RCompress.Formats.Deflate.Encode

namespace RCompress.Experiments.MixedBlocks
open Deflate LZ Wire

def lead := fixedBlock false [.lit 65,.lit 66]

/-- All three ignored alignment bits are nonzero. -/
def stored := [false,false,false] ++ [true,true,true] ++ low 16 2 ++ low 16 65533 ++ unpack [67,68]

def last := denseBlock true [.copy 4 8]
def raw := pack (lead ++ (stored ++ last))
def plain : Bytes := [65,66,67,68,65,66,67,68,65,66,67,68]

theorem legal : Stream .complete 32768 [] plain raw := by
  have first : Block .complete 32768 0 [] false [65,66] lead :=
    fixed_block (literals limits [] [65,66]) _ _ _
  have middle : Block .complete 32768 lead.length [65,66] false [67,68] stored := by
    apply Block.stored
    exact .block (ignored := [true,true,true]) (len := low 16 2)
      (check := low 16 65533) (inverse := 65533) (by decide +kernel)
      (field_iff.mpr ⟨by decide,rfl⟩) (field_iff.mpr ⟨by decide,rfl⟩) rfl
  have final : Block .complete 32768 (lead.length + stored.length)
      [65,66,67,68] true [65,66,67,68,65,66,67,68] last :=
    dense_block (ts := [.copy 4 8]) (decode_iff.mp (by decide +kernel)) _ _
  exact (StreamBits.cons first (.cons middle (.last final))).pack

theorem readback : inflate 12 raw = some plain :=
  inflate_iff.mpr ⟨by decide,legal⟩

end RCompress.Experiments.MixedBlocks
