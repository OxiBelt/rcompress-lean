import RCompress.Formats.Zstd.Templates.TreeComparison

namespace RCompress.Zstd.Templates
open Wire Huffman

/-- Force four streams even for the two small counts that can
    have an empty final lane. -/
def forced (a : Pairs.Origin) (xs : Bytes) :=
  let data := Reduction.fastHeader a ++ Pairs.parallelWire a xs
  let block := Literals.header 2 xs.length data.length true ++ data ++ [0]
  wrap [⟨true,2,block.length,block⟩]

theorem forced_ok {a : Pairs.Origin} {xs : Bytes} (live : Pairs.Valid a xs)
    (lo : 6 ≤ xs.length) (hi : xs.length ≤ 131072) (rule : WindowRule) :
    Stream (Group.profile rule) (forced a xs) xs := by
  let data := Reduction.fastHeader a ++ Pairs.parallelWire a xs
  let h : Literals.Header := ⟨2,xs.length,data.length,true⟩
  let lit := Literals.header 2 xs.length data.length true ++ data
  let byte := lit ++ [0]
  let b : Block := ⟨true,2,byte.length,byte⟩
  have len : 6 ≤ data.length ∧ data.length ≤ 65560 := by
    have cap := (Reduction.limits a).2.2
    have room := (Pairs.block_bound hi).2.2
    have need := (Pairs.span lo).1
    rw [show data = _ ++ _ from rfl,List.length_append,Pairs.sizeFour _ lo]
    omega
  have roomFor : Literals.Encodable xs.length data.length true := by
    simp [Literals.Encodable];omega
  have desc : Literals.HeaderSpec h (Literals.header 2 xs.length data.length true) :=
    Literals.coded_header (by decide) (by decide) roomFor
  have sectionOK : Literals.Section none xs (some (Pairs.book a)) lit :=
    .block desc rfl (.fresh rfl (Reduction.compactBound a).1 (Pairs.four live lo hi))
  have step : Part (Group.ctx rule) noTracks [] b xs ⟨initial,some (Pairs.book a),none⟩ :=
    .coded rfl rfl sectionOK amount (.last ..) hi
  have total : byte.length ≤ 131072 := by
    simp only [byte,lit,List.length_append,List.length_singleton,Literals.header_cost,
      ↓reduceIte,Literals.fee]
    split <;> first | omega | (split <;> omega)
  have valid : Block.Valid 131072 b := by
    simp [Block.Valid,b,Block.extent,blockLimit,total]
  have run := Decoded.cons step (.nil ..)
  rw [List.append_nil] at run
  apply frame_valid _ run
  simp only [Group.body,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact .last (Block.shape_iff.mpr ⟨valid,rfl⟩) rfl

end RCompress.Zstd.Templates
