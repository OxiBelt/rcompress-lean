import RCompress.Formats.Zstd.Huffman.Reduction.CoverageCheck

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def beginAt (j : Band) : Pairs.Origin :=
  ([0,2,5,10,19,32,50,79,122,188] : List Pairs.Origin)[j.val]'(by simp)

theorem begins : ∀ a : Pairs.Origin, (beginAt (group a)).val ≤ a.val := by decide +kernel

def endpoints :=
  (List.finRange 10).all (fun j => decide (expected j ≤ price (beginAt j)))

theorem fromEndpoints (cert : endpoints) (a : Pairs.Origin) :
    price a = bound a ∧ (fastHeader a).length = price a := by
  have check := of_decide_eq_true (List.all_eq_true.mp cert (group a) (List.mem_finRange _))
  have low : bound a ≤ price a := Nat.le_trans check (monotone (begins a))
  have hi := (compactBound a).2
  omega

theorem bestCompact (cert : endpoints) (a : Pairs.Origin) :
    BookSpec (Pairs.book a) (fastHeader a) ∧ ∀ other,
      BookSpec (Pairs.book a) other → (fastHeader a).length ≤ other.length := by
  rw [(fromEndpoints cert a).2]
  exact ⟨(compactBound a).1,(winnerVector a).2.2.2⟩

end RCompress.Zstd.Huffman.Reduction
