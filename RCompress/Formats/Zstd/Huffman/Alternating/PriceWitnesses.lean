import RCompress.Formats.Zstd.Huffman.Alternating.BinaryTables

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

def small (a : Pairs.Origin) : Bytes := (emit (menu 2) (Pairs.weights a)).getD []

theorem available (a : Pairs.Origin) {k : Nat} (two : 2 ≤ k) :
    ∃ raw, emit (menu k) (Pairs.weights a) = some raw ∧
      BookSpec (Pairs.book a) raw ∧ raw.length ≤ (a.val+23)/8+4 := by
  obtain ⟨fallback,form,len⟩ := Balanced.exact a
  have ok : Rival (menu k) (Pairs.weights a) fallback :=
    exhaustive.mpr (.inr ⟨Balanced.table,two,form⟩)
  obtain ⟨out,enc,le⟩ := possible ok
  exact ⟨out,enc,Pairs.transmitted (successful enc).2.1,by omega⟩

theorem witness (a : Pairs.Origin) :
    BookSpec (Pairs.book a) (small a) ∧ (small a).length ≤ 36 ∧
    ∀ other, Candidate 2 (Pairs.weights a) other → (small a).length ≤ other.length := by
  obtain ⟨raw,hit,tree,cap⟩ := available a (Nat.le_refl 2)
  rw [small,hit,Option.getD_some]
  exact ⟨tree,by omega,fun _ valid => (successful hit).2.2 _ (exhaustive.mpr valid)⟩

theorem receive (a : Pairs.Origin) (rest : Bytes) :
    readBook (small a ++ rest) = some (Pairs.book a,rest) :=
  book_iff.mpr ⟨_,(witness a).1,rfl⟩

end RCompress.Zstd.Huffman.Alternating
