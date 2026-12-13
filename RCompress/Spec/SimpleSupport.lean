import RCompress.Formats.Brotli.Bounds

namespace RCompress.Brotli.Run.Tiny
open PrefixCode

variable {ids : List Nat} {n : Nat}

theorem assigned (lo : 2 ≤ ids.length) (hi : ids.length ≤ 4) (bound : ∀ i ∈ ids, i < n)
    (skew : Bool) (i : Nat) : 0 < width (assignSimple n ids skew) i ↔ i ∈ ids := by
  have shape : (simpleLengths ids.length skew).length = ids.length ∧
      ∀ x ∈ simpleLengths ids.length skew, 0 < x := by
    rcases (show ids.length = 2 ∨ ids.length = 3 ∨ ids.length = 4 by omega) with h|h|h <;>
      cases skew <;> simp [simpleLengths,h]
  by_cases fit : i < n
  · rw [width,assignSimple,List.getElem?_map,List.getElem?_range fit]
    change 0 < width (simpleLengths ids.length skew) (ids.idxOf i) ↔ _
    constructor
    · intro pos
      have := width_pos pos
      rw [shape.1] at this
      exact List.idxOf_lt_length_iff.mp this
    · intro mem
      have inBounds : ids.idxOf i < (simpleLengths ids.length skew).length := by
        rw [shape.1];exact List.idxOf_lt_length_iff.mpr mem
      rw [width,List.getElem?_eq_getElem inBounds,Option.getD_some]
      exact shape.2 _ (List.getElem_mem _)
  · have out : (assignSimple n ids skew).length ≤ i := by simp [assignSimple];omega
    rw [width,List.getElem?_eq_none out]
    simp [show i ∉ ids from fun h => fit (bound i h)]

end RCompress.Brotli.Run.Tiny
