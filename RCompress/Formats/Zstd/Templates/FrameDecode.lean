import RCompress.Formats.Zstd.Templates.BlockDecode

namespace RCompress.Zstd.Templates
open Wire Huffman

def readFrame (p : Policy) (k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h bs cs => do
    if h.window ≤ p.maxWindow then
      let d ← chooseDictionary p h.dictionary
      let (out,_) ← loop (context p h d) d.tracks [] k bs
      if lengthOK h.content out.length ∧ check out h.checksum cs then some out else none
    else none

theorem readFrame_eq : readFrame = decodeFrame := by
  funext p k f
  cases f with
  | skip => rfl
  | standard => simp only [readFrame,loop_eq,decodeFrame]

theorem frame_spec {p : Policy} {k : Nat} {f : Frame} {out : Bytes} :
    readFrame p k f = some out ↔ FrameOutput p f out ∧ out.length ≤ k := by
  rw [readFrame_eq]
  exact frame_exact ..

theorem limit {p : Policy} {k : Nat} {h : Header} {bs : List Block} {sum : Option Nat}
    (oversized : p.maxWindow < h.window) :
    readFrame p k (.standard h bs sum) = none := by
  rw [readFrame,ite_eq_right (by omega)]

end RCompress.Zstd.Templates
