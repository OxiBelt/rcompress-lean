import RCompress.Formats.Zstd.Templates.LiteralBlock

namespace RCompress.Zstd.Templates
open Wire Huffman

def install (a : Pairs.Origin) (xs ys : Bytes) :=
  wrap [(Plan.mk a true).block false xs,(Plan.mk a false).block true ys]

theorem lengthInstall (a : Pairs.Origin) (xs ys : Bytes) :
    (install a xs ys).length =
      14+(Plan.mk a true).cost xs.length+(Plan.mk a false).cost ys.length := by
  have head : plainHeader.bytes.length = 6 := by decide +kernel
  simp only [install,wrap,Group.body,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,head,Plan.lengthBlock,Plan.same,Plan.precise]
  omega

theorem install_ok {a : Pairs.Origin} {xs ys : Bytes} (x : Pairs.Valid a xs)
    (y : Pairs.Valid a ys) (lo : xs.length ≤ 131072) (hi : ys.length ≤ 131072)
    (rule : WindowRule) :
    Stream (Group.profile rule) (install a xs ys) (xs++ys) := by
  let first := Plan.mk a true
  let second := Plan.mk a false
  have left : first.valid noTracks.tree xs := ⟨x,by simp [first]⟩
  have right : second.valid (first.installed noTracks).tree ys := ⟨y,fun _ => rfl⟩
  have one := Plan.transfer (p := first) (s := noTracks) left lo false rule []
  have two := Plan.transfer (p := second) (s := first.installed noTracks) right hi true rule ([]++xs)
  have result := Decoded.cons one (Decoded.cons two (.nil ..))
  rw [List.append_nil] at result
  apply frame_valid _ result
  simp only [Group.body,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact .more (Block.shape_iff.mpr ⟨first.validBlock false lo,rfl⟩) rfl
    (.last (Block.shape_iff.mpr ⟨second.validBlock true hi,rfl⟩) rfl)

end RCompress.Zstd.Templates
