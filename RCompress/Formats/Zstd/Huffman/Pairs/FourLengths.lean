import RCompress.Formats.Zstd.Huffman.Pairs.LaneTiming

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

/-- Carry the physical order, disjoint extents and predicted jump
    bytes. No validity requirement on the bodies appears here. -/
structure Split (n : Nat) (raw u v s t : Bytes) : Prop where
  ordered : raw = jump n ++ (u ++ (v ++ (s ++ t)))
  first : u.length = width n
  second : v.length = width n
  third : s.length = width n
  fourth : t.length = size (lastCount n)

theorem partition {n : Nat} {raw : Bytes} (ok : layout n raw) :
    ∃ u v s t, Split n raw u v s t := by
  obtain ⟨_,_,len,h⟩ := ok
  let m := width n
  let body := raw.drop 6
  let b := body.drop m
  let c := b.drop m
  have rest : body.length = 3*m+size (lastCount n) := by
    rw [show body = raw.drop 6 by rfl,List.length_drop,len,fourSize]
    unfold m
    omega
  have second : b.length = 2*m+size (lastCount n) := by
    rw [show b = body.drop m by rfl,List.length_drop,rest]
    omega
  have third : c.length = m+size (lastCount n) := by
    rw [show c = b.drop m by rfl,List.length_drop,second]
    omega
  refine ⟨body.take m,b.take m,c.take m,c.drop m,?_⟩
  constructor
  · rw [List.take_append_drop,show c = b.drop m by rfl,List.take_append_drop,
      show b = body.drop m by rfl,List.take_append_drop,← h]
    exact (List.take_append_drop 6 raw).symm
  · rw [List.length_take,rest,Nat.min_eq_left (by omega)]
  · rw [List.length_take,second,Nat.min_eq_left (by omega)]
  · rw [List.length_take,third,Nat.min_eq_left (by omega)]
  · rw [List.length_drop,third];omega

theorem packedSplit {n : Nat} {raw u v s t : Bytes} (parts : Split n raw u v s t)
    (lo : 6 ≤ n) (fit : width n < 2^(8*2)) : layout n raw := by
  refine ⟨lo,fit,?_,?_⟩
  · simp only [parts.ordered,List.length_append,jump_length,parts.first,parts.second,
      parts.third,parts.fourth,fourSize]
    omega
  · rw [parts.ordered,← jump_length n,List.take_left]

theorem cut_first {u : Bytes} {m : Nat} (eq : u.length = m) (rest : Bytes) :
    cut m (u++rest) = some (u,rest) := cut_iff.mpr ⟨eq,rfl⟩

end RCompress.Zstd.Huffman.Pairs
