import RCompress.Formats.Zstd.Dict.DictDefault
import RCompress.Experiments.FlatMinimum

namespace RCompress.Zstd.Dict
open Huffman

def compact : Spelling := {standard.spell with tree := WeightBound.bytes}

theorem compact_ok : Sends compact standard.tables :=
  ⟨WeightBound.flat,standard_ok.sound.offsets,standard_ok.sound.matchLengths,
    standard_ok.sound.literalLengths⟩

theorem size : compact.size = 69 := by
  have ofc : standard.spell.offsets.length = 14 := by decide +kernel
  have ml : standard.spell.matchesWire.length = 29 := by decide +kernel
  have ll : standard.spell.literals.length = 20 := by decide +kernel
  rw [Spelling.size,compact];simp only [ofc,ml,ll];rfl

theorem compact_length (c : Content) : (c.emit compact).length = 89+c.data.length := by
  rw [length,size];rfl

def make (id : Nat) (data : Bytes) := (simple id data).emit compact

theorem make_ok {id : Nat} {data : Bytes} (lo : 0 < id) (hi : id < 2^32)
    (len : 8 ≤ data.length) (r : WindowRule) :
    readDictionary r (make id data) = some ((simple id data).value standard.tables) :=
  dictionary_iff.mpr (pack compact_ok (defaultOK lo hi len r _))

/-- Compare dictionary sizes at fixed sequence descriptions and
    payload. Any legal tree reaching symbol 255 is allowed. -/
theorem smallest {s : Spelling} {t : Tables} (ok : Sends s t) (c : Content)
    (full : t.book.widths.length = 256) (off : s.offsets = compact.offsets)
    (ml : s.matchesWire = compact.matchesWire) (ll : s.literals = compact.literals) :
    (c.emit compact).length ≤ (c.emit s).length := by
  have limit := WeightBound.optimal ok.tree (by omega)
  simp only [length,Content.size,Spelling.size,off,ml,ll]
  change compact.tree.length ≤ s.tree.length at limit
  omega

end RCompress.Zstd.Dict
