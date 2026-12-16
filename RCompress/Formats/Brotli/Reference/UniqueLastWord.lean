import RCompress.Formats.Brotli.Reference.MinimumAttained

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

theorem baseOnly {n id : Nat} {cut : Bool} (lo : 4 ≤ n)
    (ref : (dict cut).Ref n id wanted) : n = 4 := by
  by_cases yes : n = 4
  · exact yes
  have cap := Dictionary.available.mp ⟨_,ref⟩
  rw [notInOtherLength lo yes] at cap
  omega

theorem onlyLast {n id k : Nat} (lo : 4 ≤ n)
    (hit : Static n (repeated true k) id wanted) :
    n = 4 ∧ id = (k+1)*fullCapacity-1 := by
  induction k generalizing id with
  | zero =>
    change Static n [dict true] id wanted at hit
    cases hit with
    | first ref =>
      have eq := baseOnly lo ref
      subst n
      have fit := Dictionary.available.mp ⟨_,ref⟩
      rw [slots] at fit
      have endAt : fullCapacity-1 ≤ id :=
        Nat.le_of_not_gt (fun h => missing h ref)
      exact ⟨rfl,by omega⟩
    | later _ tail => cases tail
  | succ k ih =>
    change Static n (dict false :: repeated true k) id wanted at hit
    cases hit with
    | first ref =>
      have eq := baseOnly lo ref
      subst n
      have wrong := originalSize ref
      contradiction
    | later over tail =>
      obtain ⟨len,whereAt⟩ := ih tail
      subst n
      rw [slots] at over whereAt
      exact ⟨rfl,by unfold fullCapacity at *;omega⟩

theorem uniqueHit {s : Standard} {large : Bool} {n id : Nat}
    (h : SourceHit s large (data true) n id wanted) : n = 4 ∧ id = finalID := by
  obtain ⟨ds,ordered,hit⟩ := h.lookup
  rw [start] at ordered
  cases ordered
  exact onlyLast h.low hit

end Example

end Boundary

end RCompress.Brotli.Singleton
