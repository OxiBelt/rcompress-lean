import RCompress.Formats.Brotli.Segmentation.CompactQueries

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def chunks (xs : Bytes) : List Bytes :=
  if xs = [] then []
  else (xs.take 4 ++ List.replicate (4-xs.length) 0) :: chunks (xs.drop 4)
termination_by xs.length
decreasing_by
  have := List.length_pos_iff.mpr (by assumption : xs ≠ [])
  rw [List.length_drop];omega

def Complete (cs : List Bytes) := ∀ p ∈ cs, p.length = 4

theorem complete (xs : Bytes) : Complete (chunks xs) := by
  rw [chunks]
  split
  · simp [Complete]
  next ne =>
    refine List.forall_mem_cons.mpr ⟨?_,complete (xs.drop 4)⟩
    rw [List.length_append,List.length_take,List.length_replicate]
    omega
termination_by xs.length
decreasing_by have := List.length_pos_iff.mpr (by assumption : xs ≠ []);rw [List.length_drop];omega

theorem countChunks (xs : Bytes) : (chunks xs).length = (xs.length+3)/4 := by
  rw [chunks]
  split
  next stop => subst xs;rfl
  next ne =>
    have := List.length_pos_iff.mpr ne
    rw [List.length_cons,countChunks (xs.drop 4),List.length_drop]
    omega
termination_by xs.length
decreasing_by have := List.length_pos_iff.mpr (by assumption : xs ≠ []);rw [List.length_drop];omega

theorem pad (xs : Bytes) :
    ∃ n < 4, (chunks xs).flatten = xs ++ List.replicate n 0 := by
  rw [chunks]
  split
  next stop => subst xs;exact ⟨0,by decide,rfl⟩
  next ne =>
    have := List.length_pos_iff.mpr ne
    rw [List.flatten_cons]
    by_cases enough : 4 ≤ xs.length
    · obtain ⟨n,lt,eq⟩ := pad (xs.drop 4)
      refine ⟨_,lt,?_⟩
      rw [Nat.sub_eq_zero_of_le enough,List.replicate_zero,List.append_nil,eq,
        ← List.append_assoc,List.take_append_drop]
    · exact ⟨4-xs.length,by omega,by
        rw [List.drop_eq_nil_of_le (by omega),chunks,ite_eq_left rfl,List.flatten_nil,
          List.append_nil,List.take_of_length_le (by omega)]⟩
termination_by xs.length
decreasing_by have := List.length_pos_iff.mpr (by assumption : xs ≠ []);rw [List.length_drop];omega

theorem paddingSafe (op : Rewrite) (q : Nat) (xs : Bytes) :
    (flags op q (chunks xs).flatten).take xs.length = flags op q xs := by
  obtain ⟨n,_,eq⟩ := pad xs
  rw [eq,Lane.splitAt]
  have h := List.take_left (l₁ := flags op q xs)
    (l₂ := flags op (ending op q xs) (List.replicate n 0))
  rw [Lane.extent] at h
  exact h

theorem badPadding :
    (applyUnits (.shift 64) true (chunks [65,65,192]).flatten).take 3 ≠
      applyUnits (.shift 64) true [65,65,192] := by decide +kernel

end Tile

end RCompress.Brotli.Segment
