import RCompress.Cost.HoleBill
import RCompress.Spec.HoleRuns
import RCompress.Spec.AuxLayout

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

variable {ws es : List Nat} {s d : Nat}

theorem five (live : covered ws) : 5 ≤ present ws := by
  let names := List.range' 1 5
  have inside : names ⊆ (List.range ws.length).filter (fun i => 0 < width ws i) := by
    intro i hit
    have h := live i (List.mem_append_left [5] hit)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (width_pos h),decide_eq_true h⟩
  have unique : names.Nodup := by decide +kernel
  have eq := Aux.padded (Nat.le_refl ws.length)
  rw [Nat.sub_self,List.replicate_zero,List.append_nil] at eq
  have count := congrArg present eq
  unfold present at count
  rw [List.filter_map,List.length_map] at count
  exact Nat.le_trans (unique.length_le_of_subset inside) (Nat.le_of_eq count)

theorem header_density (es : List Nat) :
    Aux.area es + 8*es.length ≤ 6*(fields es).length := by
  induction es with
  | nil => decide
  | cons d ds ih =>
    have slot : Aux.slot d + 8 ≤ 6*(putSmall d).length := by
      rcases d with _|(_|(_|(_|(_|d))))
      all_goals try decide
      simp [Aux.slot,Brotli.cost,putSmall]
    rw [Aux.area_cons,Aux.field_charge,List.length_cons];omega

theorem has_field (active : 0 < width (placeLengths (List.replicate s 0 ++ es)) d)
    (small : d < 18) : s ≤ clOrder.idxOf d ∧ clOrder.idxOf d < s+es.length := by
  refine ⟨?_,FlatCost.through active small⟩
  rw [width,placeLengths,List.getElem?_map,List.getElem?_range small] at active
  by_cases short : clOrder.idxOf d < s
  · rw [Option.map_some,List.getElem?_append_left (by simpa using short :
        clOrder.idxOf d < (List.replicate s 0).length),List.getElem?_replicate_of_lt short] at active
    contradiction
  · omega

end RCompress.Brotli.Write.Hole
