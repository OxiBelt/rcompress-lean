import RCompress.Formats.Zstd.Huffman.Reduction.DyadicOptimum

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem pointwise : ∀ a : Pairs.Origin, bound a ≤ Power.baseline a := by decide +kernel

theorem strictCount :
    (List.finRange 241).countP (fun a => decide (bound a < Power.baseline a)) = 223 :=
  by decide +kernel

theorem bounded (a : Pairs.Origin) :
    (fastHeader a).length ≤ (Sparse.send true (Pairs.weights a)).length := by
  rw [Power.existing]
  exact Nat.le_trans (compactBound a).2.2.1 (pointwise a)

theorem advantage {a : Pairs.Origin} {other : Bytes}
    (old : Sparse.Rival (Pairs.weights a) other) :
    (fastHeader a).length + (Power.baseline a - bound a) ≤ other.length := by
  have := Power.floor old
  have := (compactBound a).2.2.1
  have := pointwise a
  omega

theorem strict {other : Bytes} (old : Sparse.Rival (Pairs.weights 240) other) :
    (fastHeader 240).length+22 ≤ other.length := by
  have e : Power.baseline 240 - bound 240 = 22 := by decide +kernel
  rw [← e]
  exact advantage old

theorem totals :
    ((List.finRange 241).map bound).sum = 2867 ∧
    ((List.finRange 241).map Power.baseline).sum = 5166 := by decide +kernel

theorem overall :
    ((List.finRange 241).map (fun a => (fastHeader a).length)).sum + 2299 ≤
      ((List.finRange 241).map (fun a => (Sparse.send true (Pairs.weights a)).length)).sum := by
  have compare (xs : List Pairs.Origin) :
      (xs.map (fun a => (fastHeader a).length)).sum ≤ (xs.map bound).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a _ ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (compactBound a).2.2.1 ih
  have saved := compare (List.finRange 241)
  rw [totals.1] at saved
  rw [show (fun a => (Sparse.send true (Pairs.weights a)).length) = Power.baseline
        from funext Power.existing,totals.2]
  exact Nat.add_le_add_right saved 2299

end RCompress.Zstd.Huffman.Reduction
