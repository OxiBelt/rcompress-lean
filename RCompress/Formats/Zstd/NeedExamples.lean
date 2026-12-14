import RCompress.Formats.Zstd.WireNeed

namespace RCompress.Zstd.Projection

/-- Regenerated and packed literal sizes zero, one treeless stream,
    no sequence commands. The opener requires a previous Huffman tree. -/
def noBook : Block := ⟨true,2,4,[3,0,0,0]⟩

theorem blind_spot :
    Block.Shape 1024 noBook noBook.bytes ∧
    (scan noTracks 0 [noBook]).isSome = true ∧
    ¬ ∃ out s, Part ⟨1024,[],.rfc⟩ noTracks [] noBook out s := by
  refine ⟨Block.shape_iff.mpr ⟨?_,rfl⟩,?_,?_⟩
  · simp [Block.Valid,blockLimit,noBook,Block.extent]
  · decide +kernel
  · rintro ⟨out,s,spec⟩
    have le : out.length ≤ blockLimit 1024 := by
      cases spec with
      | raw _ le | coded _ _ _ _ _ le => exact le
    have e := part_iff.mpr ⟨spec,le⟩
    have empty :
        (part ⟨1024,[],.rfc⟩ noTracks [] (blockLimit 1024) noBook).isNone := by
      decide +kernel
    rw [e] at empty
    contradiction

theorem zero_rle :
    width [⟨true,1,0,[7]⟩] = 1 ∧ width [⟨true,0,0,[]⟩] = 0 := by decide +kernel

end RCompress.Zstd.Projection
