import RCompress.Cost.CutTest
import RCompress.Algorithms.BudgetRecord

namespace RCompress.Brotli.Common.Client
open Retention Resize

def source (i cap d : Nat) (ss : List Site) : Client :=
  ⟨i,cap,accumulate (size i) d ss⟩

variable {i cap d c j : Nat} {ss : List Site}

theorem source_valid (lo : 10 ≤ i) (hi : i ≤ cap) (bound : cap ≤ 62) (d : Nat) (ss : List Site) :
    (source i cap d ss).Valid d := by
  refine ⟨lo,hi,bound,?_⟩
  simp only [source,accumulate_eq,canonical]
  exact (Retention.valid ..).clipped

theorem source_iff :
    (source i cap d ss).Feasible d c j ↔
    c ≤ d ∧ 10 ≤ j ∧ j ≤ cap ∧ Preserves (size i) d (size j) (d-c) ss := by
  simp only [source,Feasible,accumulate_eq,summarize,Retention.exact,Nat.sub_le,true_and]

theorem exact (lo : 10 ≤ i) (hi : i ≤ cap) (bound : cap ≤ 62) :
    ((source i cap d ss).test d).admit c = true ↔
      c ≤ d ∧ ∃ j, 10 ≤ j ∧ j ≤ cap ∧ Preserves (size i) d (size j) (d-c) ss := by
  rw [truth (source_valid lo hi bound _ _),Has]
  simp only [source_iff]
  grind

theorem strict {x : Client} {u v : Nat} (ok : x.Valid d) (word : ¬ x.noWords)
    (a : x.Has d u) (b : x.Has d v) (lt : u < v) : x.choose u < x.choose v := by
  have on := can_move word (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) b
  have before := (least ok a).1
  have after := (least ok b).1
  have eq := (feasible ok.2.2.2 on).mp
    (And.intro (Nat.sub_le _ _) before.2.2.2)
  have next := (feasible ok.2.2.2 on).mp
    (And.intro (Nat.sub_le _ _) after.2.2.2)
  have dv := after.1
  by_cases large : x.choose v ≤ x.choose u
  · have := (Retention.compare before.2.1).mpr large
    omega
  · omega

end RCompress.Brotli.Common.Client
