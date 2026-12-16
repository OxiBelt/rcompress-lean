import RCompress.Formats.Zstd.Huffman.Reduction.DropSymbol

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem truncate {ws : List Nat} {raw : Bytes} (extra : List Nat) (min : 2 ≤ ws.length)
    (h : WeightSpec (extra++ws) raw) : ∃ out, WeightSpec ws out ∧ out.length ≤ raw.length := by
  induction extra generalizing raw with
  | nil => exact ⟨_,h,Nat.le_refl _⟩
  | cons x rest ih =>
    rw [List.cons_append] at h
    obtain ⟨_,short,le⟩ := trim (by rw [List.length_append];omega) h
    obtain ⟨v,good,smaller⟩ := ih short
    exact ⟨_,good,Nat.le_trans smaller le⟩

theorem costBound (a : Pairs.Origin) {data : Bytes} (h : WeightSpec (Pairs.weights a) data) :
    price a ≤ data.length := (winnerVector a).2.2.2 data (Pairs.transmitted h)

theorem describes (a : Pairs.Origin) : WeightSpec (Pairs.weights a) (header a) := by
  obtain ⟨ws,h,tree⟩ := (winnerVector a).1
  have exact : Complete (Pairs.weights a) (Pairs.book a).widths (Pairs.book a).depth :=
    Pairs.complete a
  have eq := (recover tree).symm.trans (recover exact)
  subst ws
  exact h

theorem monotone {a b : Pairs.Origin} (lo : a.val ≤ b.val) : price a ≤ price b := by
  have h := describes b
  have eq : Pairs.weights b = List.replicate (b.val-a.val) 0 ++ Pairs.weights a := by
    rw [Pairs.weights,Pairs.weights,← List.append_assoc,List.replicate_append_replicate,
      Nat.sub_add_cancel lo]
  rw [eq] at h
  obtain ⟨_,short,le⟩ := truncate _ (by rw [Pairs.explicit_count];omega) h
  exact Nat.le_trans (costBound _ short) (Nat.le_trans le (Nat.le_of_eq (winnerVector b).2.1))

end RCompress.Zstd.Huffman.Reduction
