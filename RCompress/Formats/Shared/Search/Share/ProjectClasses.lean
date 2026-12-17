import RCompress.Formats.Shared.Search.ClassPartition

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

def families (js : List Job) := (js.map (fun j => j.shape.family)).eraseDups
def members (js : List Job) (f : Family) := js.filter fun j => decide (j.shape.family = f)

theorem byKey {js : List Job} {f : Family} {j : Job} :
    j ∈ members js f ↔ j ∈ js ∧ j.shape.family = f := by simp [members]

theorem familyKey {js : List Job} {f : Family} :
    f ∈ families js ↔ ∃ j ∈ js, j.shape.family = f := by simp [families]

theorem present {js : List Job} {f : Family} :
    f ∈ families js ↔ (members js f) ≠ [] := by
  rw [familyKey]
  constructor
  · rintro ⟨j,mem,eq⟩ empty
    have := byKey.mpr ⟨mem,eq⟩
    rw [empty] at this;contradiction
  · intro h
    obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,byKey.mp mem⟩

theorem distinct (fs : List Family) : fs.eraseDups.Nodup := by
  cases fs with
  | nil => simp
  | cons f fs =>
    rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
    exact ⟨by simp,distinct _⟩
termination_by fs.length
decreasing_by
  rw [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem size (js : List Job) : (families js).length ≤ js.length := by
  have h : (families js).Nodup := distinct _
  have sub : families js ⊆ js.map (fun j => j.shape.family) :=
    fun _ mem => List.mem_eraseDups.mp mem
  simpa using h.length_le_of_subset sub

theorem collect {js : List Job} {j : Job} :
    j ∈ (families js).flatMap (members js) ↔ j ∈ js := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨_,_,h⟩;exact (byKey.mp h).1
  · intro h
    exact ⟨_,familyKey.mpr ⟨j,h,rfl⟩,byKey.mpr ⟨h,rfl⟩⟩

end RCompress.Shared.Search.Share
