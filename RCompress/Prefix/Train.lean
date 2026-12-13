import RCompress.Prefix.SymbolOrder

namespace RCompress.PrefixCode.PM

/-- The index permutation is retained until the lengths have been
    reconstructed. Equal frequencies are sorted stably. -/
def train (weights : Prices) (bits : Nat) : List Nat :=
  let ids := order weights
  let sorted := permute weights ids
  restore ids (complete sorted bits)

variable {weights ls : List Nat} {b : Nat}

theorem ranked (weights : Prices) :
    (order weights).Perm (List.range weights.length) ∧
    Sorted (permute weights (order weights)) :=
  ⟨byKey_perm ..,byKey_sorted ..⟩

theorem trained (depth : 0 < b) (many : 2 ≤ weights.length) (room : weights.length ≤ 2^b) :
    Complete weights.length b (train weights b) := by
  obtain ⟨perm,sorted⟩ := ranked weights
  have size := permute_size (xs := weights) perm
  have cap := complete_ok sorted depth (size ▸ room)
  have same := perm.length_eq.trans ((List.length_range).trans (size.symm.trans cap.size.symm))
  have reorder := restore_perm same
  refine complete_of_kraft ?_ many ?_
  · exact (size ▸ cap : Kraft weights.length b _).permute reorder
  · exact (area_perm reorder b).trans (complete_area sorted depth (by simpa [size]) (by simpa [size]))

theorem train_min (depth : 0 < b) (room : weights.length ≤ 2^b)
    (other : Kraft weights.length b ls) :
    pathCost weights (train weights b) ≤ pathCost weights ls ∧
    (pathCost weights (train weights b) = pathCost weights ls → (train weights b).sum ≤ ls.sum) := by
  obtain ⟨perm,sorted⟩ := ranked weights
  have size := permute_size (xs := weights) perm
  have cap := complete_ok sorted depth (size ▸ room)
  have same := perm.length_eq.trans ((List.length_range).trans (size.symm.trans cap.size.symm))
  have all : (order weights).Perm (List.range ls.length) := by rw [other.size];exact perm
  have q := other.permute (permute_perm all)
  have opt := complete_min sorted depth (by simpa [size]) (ls := permute ls (order weights))
    (by rwa [size])
  have eq := restore_cost perm same
  have bill := permute_cost perm other.size
  unfold train
  dsimp only
  rw [eq,(restore_perm same).sum_nat]
  rw [← bill,← (permute_perm all).sum_nat]
  exact opt

theorem kraft_lower {lengths : List Nat} (ok : Kraft weights.length b lengths) :
    weights.length ≤ 2^b :=
  Nat.le_trans (Nat.le_of_eq ok.size.symm) (Nat.le_trans (area_size _ _) ok.space)

theorem exists_iff {n : Nat} (depth : 0 < b) (many : 2 ≤ n) :
    (∃ ls, Complete n b ls) ↔ n ≤ 2^b := by
  constructor
  · rintro ⟨lengths,ok⟩
    exact Nat.le_trans (Nat.le_of_eq ok.size.symm) (Nat.le_trans (area_size _ _) ok.kraft.space)
  · intro fit
    have result := trained (weights := List.replicate n 0) depth (by simpa) (by simpa)
    rw [List.length_replicate] at result
    exact ⟨_,result⟩

end RCompress.PrefixCode.PM
