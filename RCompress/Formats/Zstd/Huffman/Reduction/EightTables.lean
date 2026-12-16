import RCompress.Formats.Zstd.Huffman.Reduction.FixedTableTrimming

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def fastHeader (a : Pairs.Origin) :=
  (render (selected (group a)) (Pairs.weights a)).getD []

def bound (a : Pairs.Origin) := expected (group a)

theorem compactBound (a : Pairs.Origin) :
    BookSpec (Pairs.book a) (fastHeader a) ∧
    price a ≤ (fastHeader a).length ∧ (fastHeader a).length ≤ bound a ∧ bound a ≤ 14 := by
  obtain ⟨_,le,hit⟩ := inheritPrice (domain a) (witnesses (group a))
  obtain ⟨raw,out,form,rfl⟩ := extract hit
  have cap := (runs (group a)).2.2.1
  rw [fastHeader,out,Option.getD_some]
  exact ⟨Pairs.transmitted form.toWeights,costBound _ form.toWeights,le,cap⟩

theorem compactRead (a : Pairs.Origin) (rest : Bytes) :
    readBook (fastHeader a ++ rest) = some (Pairs.book a,rest) :=
  book_iff.mpr ⟨_,(compactBound a).1,rfl⟩

theorem monotoneCap {a b : Pairs.Origin} (le : a.val ≤ b.val) : bound a ≤ bound b := by
  have first : ∀ i : Pairs.Origin, ∀ j : Band,
      i.val ≤ (stop j).val → (group i).val ≤ j.val := by decide +kernel
  have := first a (group b) (Nat.le_trans le (domain b))
  unfold bound expected
  omega

end RCompress.Zstd.Huffman.Reduction
