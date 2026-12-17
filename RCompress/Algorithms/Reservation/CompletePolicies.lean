import RCompress.Algorithms.Reservation.PolicyFrontier

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

/-- Retain the final index of each group of equal parents. -/
def cuts (s : Shape) (v : Nat) :=
  (List.range (depth s v)).filter (fun i => decide (gain s (pivot s v i) = i+1))

def frontier (s : Shape) (v : Nat) : List (List Nat) :=
  if v = 0 then [[]] else (cuts s v).map (candidate s v)

variable {p : Budget} {s : Shape} {v k : Nat} {xs : List Nat}

theorem selected : k ∈ cuts s v ↔ k < depth s v ∧ gain s (pivot s v k) = k+1 := by
  simp only [cuts,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem canonical (live : k < depth s v) :
    ∃ j, j ∈ cuts s v ∧ pivot s v k = pivot s v j := by
  let g := gain s (pivot s v k)
  have lower : k+1 ≤ g := (qualified _ _ _).2
  have limit : g ≤ depth s (pivot s v k+1) := (limits _ _).2
  have hi := depthMono s (show pivot s v k+1 ≤ v from (bounds s live).2.1)
  have eq : pivot s v k = pivot s v (g-1) :=
    (plateau s v (by omega : k ≤ g-1)).mpr (show g-1+1 ≤ g by omega)
  refine ⟨_,selected.mpr ⟨?_,?_⟩,eq⟩
  · omega
  · rw [← eq]
    change g = _
    omega

theorem complete (ok : Applies p s) : xs ∈ frontier s v ↔ Efficient p v xs := by
  rw [frontier]
  split
  next z =>
    subst v
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact efficient (zero p 0)
    · intro h
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.1.1.height)
  next pos =>
    rw [List.mem_map]
    constructor
    · rintro ⟨k,chosen,rfl⟩
      exact member ok (selected.mp chosen).1
    · intro good
      obtain ⟨i,live,eq⟩ := representative ok (by omega) good
      obtain ⟨j,found,same⟩ := canonical live
      exact ⟨j,found,by rw [eq,candidate,candidate,same]⟩

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
