import RCompress.Formats.Zstd.Dict.DictBudget

namespace RCompress.Zstd.Dict
open Wire

variable {s : Spelling} {t : Tables} {r : WindowRule} {c : Content}

def pass (r : WindowRule) (c : Content) (n : Nat) :=
  [c.repeats.first,c.repeats.second,c.repeats.third].all fun d =>
    decide (repeatOK r (c.size n) c.data.length d)

theorem passed (ok : c.bounds) (r : WindowRule) (n : Nat) :
    pass r c n = true ↔ c.admissible r n := by
  simp [pass,Content.admissible,ok]

theorem parsed (valid : Sends s t) (ok : c.bounds) (r : WindowRule) :
    readDictionary r (c.emit s) =
      if c.admissible r s.size then some (c.value t) else none := by
  have tree {b : Huffman.Book} {xs : Bytes} (yes : Huffman.BookSpec b xs) (tail : Bytes) :
      Huffman.readBook (xs++tail) = some (b,tail) :=
    Huffman.book_iff.mpr ⟨_,yes,rfl⟩
  have table {cfg f xs} (hit : Seq.ColumnSpec cfg none 2 f xs) (tail : Bytes) :
      Seq.readColumn cfg none 2 (xs++tail) = some (f,tail) :=
    Seq.column_iff.mpr ⟨_,hit,rfl⟩
  obtain ⟨lo,id,a,b,z⟩ := id ok
  have len := length c s
  simp only [Content.emit,List.append_assoc] at len
  have flag := passed ok r s.size
  unfold pass at flag
  simp only [Content.emit,readDictionary,List.append_assoc,readLittle_emit (by decide : 0xec30a437 < 2^(8*4)),
    Option.bind_eq_bind,Option.bind_some,readLittle_emit (n := 4) id,lo,true_and,↓reduceIte,tree valid.tree,
    table valid.offsets,table valid.matchLengths,table valid.literalLengths,
    readLittle_emit (n := 4) a,readLittle_emit (n := 4) b,readLittle_emit (n := 4) z,len,flag]
  rfl

theorem inverseFailure (valid : Sends s t) (ok : c.bounds) :
    readDictionary r (c.emit s) = none ↔ ¬c.admissible r s.size := by
  rw [parsed valid ok];split <;> simp_all

end RCompress.Zstd.Dict
