import RCompress.Formats.Zstd.Huffman.Reduction.DyadicSeparation

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem five {ws : List Nat} {raw : Bytes} (n : 15 ≤ ws.length)
    (h : WeightSpec ws raw) : 5 ≤ raw.length := by
  rcases allMethods h with plain|⟨d,form⟩
  · rw [plain.price.2,bytesDirect]
    omega
  obtain ⟨head,body,desc,payload,_,rfl⟩ := form
  have two := Power.two desc
  have low := desc.valid.1
  obtain ⟨_,i,j,p,q,data,a,b,_,rfl⟩ := payload
  have x : p.length = d.log := by rw [← List.length_reverse];exact a.1
  have y : q.length = d.log := by rw [← List.length_reverse];exact b.1
  simp only [List.length_append,little_length,Reverse.finish_size,x,y]
  omega

theorem limits (a : Pairs.Origin) :
    5 ≤ price a ∧ price a ≤ (fastHeader a).length ∧ (fastHeader a).length ≤ 14 := by
  have floor := five (by rw [Pairs.explicit_count];omega) (describes a)
  rw [(winnerVector a).2.1] at floor
  exact ⟨floor,(compactBound a).2.1,Nat.le_trans (compactBound a).2.2.1 (compactBound a).2.2.2⟩

theorem firstPair {a : Pairs.Origin} (lo : a.val ≤ 1) :
    price a = 5 ∧ (fastHeader a).length = 5 := by
  have group0 : group a = 0 := by simp [group,lo]
  have hi := (compactBound a).2.2.1
  rw [bound,group0,show expected 0 = 5 by rfl] at hi
  have := limits a
  omega

theorem bestWindow (e : endpoints) {a : Pairs.Origin} {xs other : Bytes}
    (admits : Pairs.Valid a xs) (shape : BookSpec (Pairs.book a) other) :
    (fastHeader (earliest xs)).length ≤ other.length := by
  rw [(fromEndpoints e _).2]
  exact Nat.le_trans (monotone (below admits).1) ((winnerVector a).2.2.2 _ shape)

end RCompress.Zstd.Huffman.Reduction
