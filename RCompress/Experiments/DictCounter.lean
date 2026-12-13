import RCompress.Formats.Zstd.Dict.DictDefault
import RCompress.Formats.Zstd.Dict.DictReopen

namespace RCompress.Zstd.Dict.Example
open FSE Huffman

def book : Book := ⟨[2,2,2,2],2,by decide⟩
def explicit := [1,1,1]
def tree : Tables := ⟨book,Seq.defaults⟩
def short := {standard.spell with tree := directWeights explicit}
def long := {short with tree := [4,16,63,7,9]}
def content : Content := ⟨43013,⟨94,4,8⟩,[11,22,33,44,55,66,77,88]⟩

theorem unweighted : Complete explicit book.widths book.depth := finish_iff.mp (by decide +kernel)

theorem pair : Sends short tree ∧ Sends long tree := by
  have good : (Description.mk 5 [16,16]).Valid 6 12 :=
    (eligible_iff ..).mp (by decide +kernel)
  have packed : compressedWeights ⟨5,[16,16]⟩ explicit = some long.tree := by decide +kernel
  have base := standard_ok.sound
  exact ⟨⟨⟨_,direct_spec (by decide) (by decide) (by simp [explicit]),unweighted⟩,
      base.offsets,base.matchLengths,base.literalLengths⟩,
    ⟨⟨_,compressed_spec good (by decide) packed,unweighted⟩,
      base.offsets,base.matchLengths,base.literalLengths⟩⟩

theorem fieldSize : short.size = 66 ∧ long.size = 68 := by
  have ofc : standard.spell.offsets.length = 14 := by decide +kernel
  have ml : standard.spell.matchesWire.length = 29 := by decide +kernel
  have ll : standard.spell.literals.length = 20 := by decide +kernel
  simp only [Spelling.size,short,long,ofc,ml,ll];decide +kernel

theorem inRange : content.bounds := by unfold Content.bounds;decide

theorem budget : content.floor = 67 := by decide

theorem choices :
    content.admissible .rfc long.size ∧ ¬content.admissible .rfc short.size ∧
      ∀ s, ¬content.admissible .inclusive s := by
  simp only [threshold,portable,inRange,budget,fieldSize.1,fieldSize.2]
  exact ⟨⟨trivial,by unfold Repeats.Positive;decide,by decide⟩,by unfold Repeats.Positive;decide,fun _ => by unfold Repeats.Positive;decide⟩

theorem regression :
    readDictionary .rfc (content.emit long) = some (content.value tree) ∧
    readDictionary .rfc (content.emit short) = none ∧
    (content.emit short).length < (content.emit long).length := by
  refine ⟨dictionary_iff.mpr (pack pair.2 choices.1),(inverseFailure pair.1 inRange).mpr choices.2.1,?_⟩
  rw [length,length,fieldSize.1,fieldSize.2];decide

theorem recovered : best .rfc content [short,long] = some long := by
  simp [best,candidates,choices.1,choices.2.1]

end RCompress.Zstd.Dict.Example
