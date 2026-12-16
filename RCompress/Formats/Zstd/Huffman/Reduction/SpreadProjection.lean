import RCompress.Formats.Zstd.Huffman.Reduction.ObservedProjection

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem scatter_map (f : Nat → Nat) (a : Array Nat) (ps : List (Nat × Nat)) :
    (scatter a ps).map f = scatter (a.map f) (ps.map (Prod.map id f)) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    change (scatter (a.setIfInBounds p.1 p.2) ps).map f =
      scatter ((a.map f).setIfInBounds p.1 (f p.2)) (ps.map (Prod.map id f))
    rw [ih,Array.map_setIfInBounds]

theorem projectedTable {m : Nat} {ps qs : Distribution} (log : Nat) (x y : Int)
    (p : Fits m ps) (q : Fits m qs) (same : count ps = count qs) :
    (symbols log (x::y::ps)).toList.map visible =
    (symbols log (x::y::qs)).toList.map visible := by
  rw [← Array.toList_map,← Array.toList_map,symbols,symbols,scatter_map,scatter_map,
    positions_eq log x y p q same]

theorem keep {i : Nat} (small : i < 2) (xs : List Nat) (n : Nat) :
    positions (xs.map visible) i n = positions xs i n := by
  unfold positions
  apply List.filter_congr
  intro j _
  rw [List.getElem?_map]
  cases xs[j]? with
  | none => rfl
  | some k =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.map_some,beq_iff_eq,Option.some.injEq,visible]
    omega

end RCompress.Zstd.Huffman.Reduction
