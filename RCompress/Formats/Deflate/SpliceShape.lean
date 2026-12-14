import RCompress.Formats.Deflate.SpliceParts

namespace RCompress.Deflate.Splice
open LZ Wire

variable {rule : Dynamic.Rule} {h xs raw : Bytes} {bs : Bits} {w pos : Nat}

theorem decompose (ok : StreamBits rule w pos h xs bs) :
    ∃ ps : List Piece, ps ≠ [] ∧ Original pos ps ∧
      Emits rule w h xs ps ∧ bs = encode pos ps := by
  induction ok with
  | @last pos h out data one =>
    obtain ⟨ts,unit,path⟩ := Live.block_eq.mp one
    obtain ⟨a,spell,located,rfl⟩ := reopen unit
    refine ⟨[a],by simp,⟨located,trivial⟩,⟨ts,?_,path⟩,by simp [encode]⟩
    simpa using Parts.cons spell (.nil)
  | @cons pos h x y left right one _ ih =>
    obtain ⟨ts,unit,path⟩ := Live.block_eq.mp one
    obtain ⟨a,spell,located,rfl⟩ := reopen unit
    obtain ⟨ps,live,origin,⟨us,tail,later⟩,eq⟩ := ih
    have ne : ps.isEmpty = false := by simpa
    exact ⟨a::ps,by simp,by rw [Original,ne];exact ⟨located,origin⟩,
      ⟨_,.cons spell tail,expands_append.mpr ⟨_,_,path,later,rfl⟩⟩,
      by rw [encode,ne,eq]⟩

def Field (rule : Dynamic.Rule) (w : Nat) (h xs raw : Bytes) :=
  ∃ ps : List Piece, ps ≠ [] ∧ Original 0 ps ∧ Emits rule w h xs ps ∧
    ∃ pad : Bits, pad.length < 8 ∧ unpack raw = encode 0 ps ++ pad

theorem exact : Stream rule w h xs raw ↔ Field rule w h xs raw := by
  constructor
  · rintro ⟨_,pad,body,short,eq⟩
    obtain ⟨_,ne,layout,meaning,rfl⟩ := decompose body
    exact ⟨_,ne,layout,meaning,pad,short,eq⟩
  · rintro ⟨ps,ne,_,⟨ts,path,valid⟩,pad,short,eq⟩
    exact ⟨_,_,Live.path_stream _ _ _ _ _ (path.valid ne _) valid,short,eq⟩

end RCompress.Deflate.Splice
