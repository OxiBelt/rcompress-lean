import RCompress.Formats.Zstd.Dict.DictSchema
import RCompress.Formats.Zstd.Dict.DictBudget
import RCompress.Cost.StreamBudget

namespace RCompress.Zstd.Dict
open Wire FSE Huffman

def template (b : Book) (ws : List Nat) : Parameters :=
  ⟨b,ws,⟨6,defaultLL⟩,⟨5,defaultOF⟩,⟨6,defaultML⟩⟩

def standard := template Training.flat (List.replicate 255 1)

theorem template_ok {b : Book} {ws : List Nat} (ok : Complete ws b.widths b.depth) :
    (template b ws).Valid := by
  refine ⟨ok,?_,?_,?_⟩
  · change (Description.mk 6 defaultLL).Valid 9 36
    rw [← eligible_iff];decide +kernel
  · change (Description.mk 5 defaultOF).Valid 8 defaultOF.length
    rw [← eligible_iff];decide +kernel
  · change (Description.mk 6 defaultML).Valid 9 53
    rw [← eligible_iff];decide +kernel

theorem standard_ok : standard.Valid := by
  apply template_ok
  apply finish_iff.mp
  decide +kernel

theorem standard_tables : standard.tables = ⟨Training.flat,Seq.defaults⟩ := rfl

def simple (id : Nat) (data : Bytes) : Content := ⟨id,initial,data⟩

theorem defaultOK {id : Nat} {data : Bytes} (lo : 0 < id) (hi : id < 2^32)
    (len : 8 ≤ data.length) (r : WindowRule) (k : Nat) : (simple id data).admissible r k := by
  have strong : (simple id data).admissible .inclusive standard.spell.size := by
    rw [portable]
    exact ⟨⟨lo,hi,by change 1 < 2^32;decide,by change 4 < 2^32;decide,
      by change 8 < 2^32;decide⟩,by change initial.Positive;unfold Repeats.Positive;decide,len⟩
  exact freely strong _ _

theorem standard_read {id : Nat} {data : Bytes} (lo : 0 < id) (hi : id < 2^32)
    (len : 8 ≤ data.length) (r : WindowRule) :
    readDictionary r ((simple id data).emit standard.spell) =
      some ((simple id data).value ⟨Training.flat,Seq.defaults⟩) :=
  dictionary_iff.mpr (pack standard_ok.sound (defaultOK lo hi len r _))

theorem choices {id : Nat} {data : Bytes} (lo : 0 < id) (hi : id < 2^32)
    (len : 8 ≤ data.length) :
    rawDictionary data = some ⟨0,data,noTracks⟩ ∧
    ∀ r, encode r (simple id data) standard = some ((simple id data).emit standard.spell) := by
  exact ⟨raw_dictionary_iff.mpr ⟨len,rfl⟩,fun r =>
    encode_iff.mpr ⟨standard_ok,defaultOK lo hi len r _,rfl⟩⟩

end RCompress.Zstd.Dict
