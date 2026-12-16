import RCompress.Formats.Deflate.Learned.DistanceOrdinal

namespace RCompress.Deflate.Learned
open RCompress.Deflate.Dynamic

def alphabet (b : Books) :=
  let r := rates b
  (List.range' 1 28).filter (fun p => r.contains p)

variable {b : Books} {xs : List Nat} {p : Nat}

theorem all_prices : p ∈ alphabet b ↔ Has b p := by
  simp only [alphabet,List.mem_filter,List.contains_iff_mem,occurs]
  refine and_iff_right_of_imp ?_
  intro yes
  obtain ⟨lo,hi,_⟩ := inside yes
  exact List.mem_range'.mpr ⟨p-1,by omega,by omega⟩

theorem unique (b : Books) : (alphabet b).Nodup :=
  (List.nodup_range' ..).filter _

theorem at_most (distinct : xs.Nodup) (active : ∀ x ∈ xs, Has b x) :
    xs.length ≤ 27 := by
  have no : (xs.map (index (hole b))).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro x y left right ne eq
    exact ne ((equal (active x left) (active y right)).mp eq)
  have codes : xs.map (index (hole b)) ⊆ List.range 27 := by
    intro i hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    exact List.mem_range.mpr (rank (active _ mem)).1
  have bound := no.length_le_of_subset codes
  rwa [List.length_map,List.length_range] at bound

theorem maximum (b : Books) : (alphabet b).length ≤ 27 :=
  at_most (b := b) (unique b) (fun _ hit => all_prices.mp hit)

theorem every (b : Books) (p : Nat) (ok : Has b p) :
    ∃ i ∈ List.range 27, restore (hole b) i = p :=
  ⟨_,List.mem_range.mpr (rank ok).1,(rank ok).2⟩

end RCompress.Deflate.Learned
