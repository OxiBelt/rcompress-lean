import RCompress.Formats.Zstd.Templates.Schedule.BudgetFrame

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

namespace Nested

def intervalChunk (a b n : Nat) : Bytes := List.replicate (n-1) (UInt8.ofNat a) ++ [UInt8.ofNat b]
def left := intervalChunk 239 254 39
def both := intervalChunk 239 253 39
def right := intervalChunk 238 253 38
def raw : Bytes := [0,255]
def source := [left,raw,both,right,left,raw]

theorem fees :
    job left = ⟨42,27,[239]⟩ ∧ job raw = ⟨5,9,[]⟩ ∧
    job both = ⟨42,27,[238,239]⟩ ∧ job right = ⟨41,27,[238]⟩ := by decide +kernel

theorem blocks :
    divide 1 source = [[left],[raw],[both],[right],[left],[raw]] ∧
    divide 2 source = [[left,raw],[both,right],[left,raw]] := by
  simp [source,divide]

theorem sized : Fits source ∧ source ≠ [] := by
  simp [source,Fits]
  decide

theorem reversal :
    (planned 1 source).length = 152 ∧ (planned 2 source).length = 166 ∧
    (frame source).length = 152 := by
  rw [(framed 1 sized.1 sized.2 .rfc).2,(framed 2 sized.1 sized.2 .rfc).2,forecast sized.1,
    blocks.1,blocks.2]
  simp only [bill,value,endAt,decisionAt,predicted,(correct _).2.2,source,jobs,List.map_cons,
    List.map_nil,fees.1,fees.2.1,fees.2.2.1,fees.2.2.2]
  decide +kernel

end Nested

end Robust

end RCompress.Zstd.Templates.Schedule
