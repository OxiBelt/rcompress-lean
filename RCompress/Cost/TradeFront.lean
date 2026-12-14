import RCompress.Cost.TradeCover

namespace RCompress.Brotli.Retention
open Resize

variable {p : Budget} {i j u d k v cap : Nat}

theorem Within.strict (h : p.Valid (size i) d) (lo : 10 ≤ i)
    (yes : Within p (size i) d cap j) (earlier : Admitted p i d cap u v)
    (lt : u < j) : keep p (size i) d j < v := by
  have hi := Nat.le_trans yes.2 (Nat.min_le_right ..)
  have first := earlier.first
  rw [endAt] at hi
  split at hi
  next on =>
    have step := yes.valid h lo
    have small : size u < size j := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt lt ((compare earlier.1).mp h))
    rw [rising h on earlier.2.2 step.2.2 small]
    dsimp only at hi
    split at hi
    · exact (before earlier.1).mpr (Nat.lt_of_lt_of_le lt hi)
    · exact Nat.lt_of_lt_of_le small (size_le.mpr hi)
  next => omega

theorem minimal_iff (h : p.Valid (size i) d) (lo : 10 ≤ i) :
    Minimal p i d cap j k ↔ Within p (size i) d cap j ∧ k = keep p (size i) d j := by
  constructor
  · rintro ⟨x,ok⟩
    obtain ⟨_,yes,small,cheap⟩ := capacity h lo x
    obtain ⟨rfl,rfl⟩ := ok _ _ (yes.valid h lo) small cheap
    exact ⟨yes,rfl⟩
  · rintro ⟨yes,rfl⟩
    refine ⟨yes.valid h lo,?_⟩
    intro u v alt le cheaper
    have same : u = j := by
      by_cases lower : u < j
      · have := Within.strict h lo yes alt lower
        omega
      · omega
    subst u
    exact ⟨rfl,Nat.le_antisymm cheaper (bestAt h alt)⟩

def frontier (p : Budget) (i d cap : Nat) : List (Nat × Nat) :=
  let top := min cap (endAt p (size i) d)
  let start := beginAt p
  (List.range' start (top+1-start)).map fun x => (x,keep p (size i) d x)

theorem frontier_iff (h : p.Valid (size i) d) (lo : 10 ≤ i) :
    (j,k) ∈ frontier p i d cap ↔ Minimal p i d cap j k := by
  rw [minimal_iff h lo]
  simp only [frontier,List.mem_map,List.mem_range',Prod.mk.injEq,Within]
  constructor
  · rintro ⟨_,bounds,rfl,rfl⟩
    exact ⟨by omega,rfl⟩
  · rintro ⟨bounds,rfl⟩
    exact ⟨j,⟨j-beginAt p,by omega,by omega⟩,rfl,rfl⟩

theorem output_sensitive (p : Budget) (i d cap : Nat) :
    (frontier p i d cap).length = min cap (endAt p (size i) d) + 1 - beginAt p ∧
      (frontier p i d cap).length ≤ cap-9 := by
  have lo : 10 ≤ beginAt p := Nat.le_max_left ..
  simp only [frontier,List.length_map,List.length_range']
  exact ⟨True.intro,by omega⟩

end RCompress.Brotli.Retention
