import RCompress.Formats.Zstd.Catalogue.Relabel.PreservedHeader
import RCompress.Formats.Zstd.Catalogue.Relabel.SourceEffect

namespace RCompress.Zstd.Catalogue.Relabel

variable {p q : Policy} {h : Header} {id : Nat} {bs : List Block}
  {cs : Option Nat} {x : Bytes}

theorem decoderEq (same : Equivalent p q h.dictionary id)
    (win : h.window ≤ p.maxWindow ↔ h.window ≤ q.maxWindow) (k : Nat) :
    decodeFrame p k (.standard h bs cs) = decodeFrame q k (.standard (rename h id) bs cs) := by
  obtain ⟨rule,a,b,left,right,tables,data⟩ := same
  by_cases le : h.window ≤ p.maxWindow
  · simp [decodeFrame,rename,left,right,le,win.mp le,context,rule,tables,data]
    rfl
  · simp [decodeFrame,rename,le,mt win.mpr le]

theorem resultIff (same : Equivalent p q h.dictionary id)
    (win : h.window ≤ p.maxWindow ↔ h.window ≤ q.maxWindow) :
    FrameOutput p (.standard h bs cs) x ↔
    FrameOutput q (.standard (rename h id) bs cs) x := by
  have a (policy : Policy) (f : Frame) :
      FrameOutput policy f x ↔ decodeFrame policy x.length f = some x := by
    rw [frame_exact];simp
  rw [a,a,decoderEq same win]

theorem preserve (same : Equivalent p q h.dictionary id)
    (fits : h.window ≤ q.maxWindow) (old : FrameOutput p (.standard h bs cs) x) :
    FrameOutput q (.standard (rename h id) bs cs) x := by
  have origin : h.window ≤ p.maxWindow := by cases old;assumption
  exact (resultIff same (iff_of_true origin fits)).mp old

end RCompress.Zstd.Catalogue.Relabel
