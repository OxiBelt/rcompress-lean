import RCompress.Algorithms.Waves.ProbeArray

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP

def addresses (n : Nat) := (List.range (2^n)).map (subset n)

theorem unique_address (n : Nat) : (addresses n).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem (p := List.nodup_range) ?_
  intro a b left right ne eq
  exact ne (identified (List.mem_range.mp left) (List.mem_range.mp right) eq)

theorem same_addresses (n : Nat) : (addresses n).Perm (subsets (edges n)) := by
  have sub : addresses n ⊆ subsets (edges n) := by
    intro x hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact member.mpr List.filter_sublist
  apply (List.perm_ext_iff_of_nodup (unique_address n) (distinct_sets (distinct n))).mpr
  intro x
  refine ⟨fun h => sub h,?_⟩
  intro yes
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_cons.mpr ⟨no,unique_address n⟩
  have len := nd.length_le_of_subset (List.cons_subset.mpr ⟨yes,sub⟩)
  rw [List.length_cons,addresses,List.length_map,List.length_range,extent,edges,
    List.length_map,List.length_finRange] at len
  omega

theorem stable_moves {α : Type} {xs ys : List (List α)} (perm : xs.Perm ys) :
    moves xs = moves ys := by
  induction perm with
  | nil => rfl
  | cons i p ih => simp [moves] at *;exact ih
  | swap => simp [moves];omega
  | trans _ _ a b => exact a.trans b

theorem direct_transitions (n : Nat) : moves (addresses n) = n*2^n/2 :=
  (stable_moves (same_addresses n)).trans (transitions n)

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
