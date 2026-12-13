import RCompress.Algorithms.Demand.GroupRun

namespace RCompress.LZ.Demand
open Std

variable {p : Limits} {h x : Bytes} {ts : List Token} {cap : Nat} {roots : Set}

theorem group_bound (valid : Expands p h ts x)
    (within : Bank.Within p (h.length+x.length) roots) :
    ∀ group ∈ (stages cap h.length ts roots).groups,
      group.length ≤ min (max 1 p.maxLength) (p.window+1) := by
  induction valid with
  | nil => simp [stages,group,tag]
  | @cons h t ts x y step rest ih =>
    rw [List.length_append,← Nat.add_assoc,← List.length_append] at within
    rw [stages_cons,← step.size,← List.length_append]
    intro g mem
    rcases List.mem_cons.mp mem with rfl|member
    · let cuts := (solve cap (h++x).length ts roots).need
      have bound := Bank.required rest within cap
      have sub : (carve h.length cuts).2 ⊆ List.range' (h.length+1) x.length := by
        intro i m
        obtain ⟨hit,gt⟩ := (partition _ _ _).2.mp m
        have le := (bound i hit).2
        rw [List.length_append] at le
        exact List.mem_range'_1.mpr (by omega)
      have sub' : (carve h.length cuts).2 ⊆
          List.range' ((h++x).length-p.window) (p.window+1) := by
        intro i m
        have le := bound i ((partition _ _ _).2.mp m).1
        exact List.mem_range'_1.mpr (by omega)
      have a := (unique ..).length_le_of_subset sub
      have b := (unique ..).length_le_of_subset sub'
      rw [List.length_range'] at a b
      simp only [advance,List.append_nil,List.length_map,stage_need]
      exact Nat.le_min.mpr ⟨Nat.le_trans a step.bounded,b⟩
    · exact ih within g member

end RCompress.LZ.Demand
