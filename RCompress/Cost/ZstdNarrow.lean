import RCompress.Algorithms.ZstdGraph

namespace RCompress.Zstd.Estimate
open RCompress.Zstd.Seq LZ Bellman Wire

variable {g : Graph} {v : View} {i : Nat}

/-- A literal is always admissible. The suffix may choose a cheaper route. -/
theorem suffix_bound {i : Nat} (ok : Certificate g price v 0) (inside : i ≤ g.input.size) :
    (v i).score ≤ 200*(g.input.size-i) := by
  by_cases endPos : g.input.size = i
  · subst i;rw [ok.endCost];omega
  have live : i < g.input.size := by omega
  have le := (ok.step i (Nat.zero_le _) live).lower (g.seed i) (Graph.seed_ok live)
  have next := suffix_bound (i := i+1) ok live
  change (v i).score ≤ 200 + (v (i+1)).score at le
  omega
termination_by g.input.size-i
decreasing_by omega

theorem step_bound {t : Token} {a : Buffer} {k : Nat} (ok : Edge (restricted k) a i t) :
    price t ≤ 1111 := by
  cases t with
  | lit => exact (by decide : 200 ≤ 1111)
  | copy d n =>
    obtain ⟨range,_,_,_,_⟩ := edge_copy.mp ok
    have low : 3 ≤ n := range.2.2.1
    have high : n ≤ min 131072 k := range.2.2.2
    have distance : d ≤ 131071 := range.1
    have small : (d+3).log2 < 18 := (Nat.log2_lt (by omega)).mpr (by omega)
    have upper := (ml_range (Band.find n matchBands)).2
    obtain ⟨b,atIdx,_⟩ := Band.locate match_valid low (by omega)
    have maxWidth : matchBands.all (fun b => decide (b.width ≤ 16)) = true := by decide +kernel
    have w : b.width ≤ 16 :=
      of_decide_eq_true (List.all_eq_true.mp maxWidth b (List.mem_of_getElem? atIdx))
    rw [price,lengthFee,offsetFee,extraML,Band.selected_at atIdx,firstPrice,updateBits]
    split <;> omega

theorem narrow {k buckets depth : Nat} {xs : Bytes} {t : Token}
    (ok : Certificate (graph k buckets depth xs) price v 0)
    (edge : (graph k buckets depth xs).Allowed i t)
    (small : xs.length ≤ 131072) :
    offer price (costs v) i t < 2^25 := by
  have step := step_bound (a := xs.toArray) (k := k) edge.1
  have suffix := suffix_bound ok edge.1.move.2
  have size : (graph k buckets depth xs).input.size = xs.length := List.size_toArray ..
  rw [size] at suffix
  unfold offer costs
  omega

end RCompress.Zstd.Estimate
