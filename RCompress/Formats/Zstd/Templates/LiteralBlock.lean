import RCompress.Formats.Zstd.Templates.EmptySections

namespace RCompress.Zstd.Templates
open Wire Huffman

variable {p : Plan} {s : Tracks} {xs : Bytes}

theorem Plan.validBlock (p : Plan) (last : Bool) (lim : xs.length ≤ 131072) :
    Block.Valid 131072 (p.block last xs) := by
  have le := p.byteCap lim
  simp only [Block.Valid,blockLimit,Plan.block,List.length_append,List.length_singleton,
    p.length,Block.extent]
  simp
  omega

theorem Plan.transfer (admit : p.valid s.tree xs) (lim : xs.length ≤ 131072)
    (last : Bool) (rule : WindowRule) (hist : Bytes) :
    Part (Group.ctx rule) s hist (p.block last xs) xs (p.installed s) :=
  .coded rfl rfl (Plan.spec admit lim) amount (.last ..) lim

theorem Plan.decode (admit : p.valid s.tree xs) (lim : xs.length ≤ 131072)
    (last : Bool) (rule : WindowRule) (hist : Bytes) :
    Templates.block (Group.ctx rule) s hist xs.length (p.block last xs) =
      some (xs,p.installed s) :=
  block_spec.mpr ⟨Plan.transfer admit lim last rule hist,Nat.le_refl _⟩

def wrap (bs : List Block) := plainHeader.bytes ++ Group.body bs

theorem frame_valid {bs : List Block} {rule : WindowRule} {finalState : Tracks}
    (shape : BlockStream 131072 bs (Group.body bs))
    (run : Decoded (Group.ctx rule) noTracks [] bs xs finalState) :
    Stream (Group.profile rule) (wrap bs) xs := by
  have head : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have frame := FrameSpec.standard head shape (checksum := none) (tr := []) rfl
  rw [List.append_nil] at frame
  have sem := FrameOutput.standard (p := Group.profile rule) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide : 131072 ≤ httpMax) rfl run
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) frame.progress),
    [.standard ⟨131072,0,none,false⟩ bs none],?_,?_⟩
  · simpa [wrap] using Series.cons frame Series.empty
  · simpa using Joined.cons sem Joined.nil

end RCompress.Zstd.Templates
