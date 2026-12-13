import RCompress.Cost.HoleDirect

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

variable {ws es : List Nat} {s : Nat} {ops : List Op} {t : Repetition} {c : Code}

theorem strict (skip : s ∈ Aux.skips) (len : s+es.length ≤ 18) (small : Aux.Small es)
    (built : buildCL s es = some c) (on : Supported c ops)
    (fit : Fits ws 15) (ok : Expands {} ops ws t) (live : covered ws)
    (full : mass 15 ws = 32768) :
    required ws ≤ (witness s es c ops).length + bill ws events := by
  have target : required ws ≤ 38 := by unfold required;split <;> omega
  have data := (lower live full).1
  have cap := Aux.skip_size skip
  rw [witness,List.length_append,List.length_append,low_length]
  rcases alternatives built with long|final
  · have := fields_cost es;omega
  cases c with
  | single i =>
    obtain ⟨_,_,bad⟩ := complete_inv final
    contradiction
  | regular a =>
    have starts := fun early => leading ok early skip final on
    have big : s ≠ 0 → 18 ≤ bill ws events :=
      fun ne => (large (fun h => ne (starts h)) live full).1
    have used (i : Nat) (lt : i < 18) (use : Uses ops i) :
        clOrder.idxOf i < s+es.length ∧
        2*es.length + ops.length + 2 + extraBits i ≤
          (fields es).length + (Run.encode (.regular a) ops).length := by
      obtain ⟨op,seen,rfl⟩ := use
      have hit : [op.symbol] ⊆ ops.map Op.symbol := by
        intro j m
        rw [List.mem_singleton.mp m]
        exact List.mem_map_of_mem seen
      have saved := premium len final on (by simp : [op.symbol].Nodup) hit
      refine ⟨?_,by simpa using saved⟩
      obtain ⟨_,_,eq⟩ := complete_inv final
      cases eq
      exact (has_field (s := s) (es := es) (d := op.symbol) (on _ seen) lt).2
    by_cases hit : Uses ops 16
    · obtain ⟨index,charge⟩ := used 16 (by decide) hit
      change 8 < s+es.length at index
      rw [show extraBits 16 = 2 by rfl] at charge
      have two := more_than_one ok hit full
      omega
    obtain ⟨count,ordinary⟩ := no_copy ok hit
    by_cases zero : Uses ops 17
    · obtain ⟨index,charge⟩ := used 17 (by decide) zero
      change 6 < s+es.length at index
      rw [show extraBits 17 = 3 by rfl] at charge
      have := five live
      omega
    exact plain fit live full len (Aux.regular_info len small built).1 cap final on (ordinary zero) starts

end RCompress.Brotli.Write.Hole
