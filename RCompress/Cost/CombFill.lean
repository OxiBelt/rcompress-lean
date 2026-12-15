import RCompress.Cost.CombChoices

namespace RCompress.PrefixCode.Bid.Comb
open Dual

variable {b d : Nat}

theorem no_change (low : 0 < d) (hi : d ≤ b) :
    fillOne b d 0 = d ∧ left b d 0 = 0 := by
  have same : fillOne b d 0 = d := by
    rw [fillOne,Nat.add_zero,slots,Nat.log2_two_pow];omega
  exact ⟨same,by rw [left,same];simp⟩

theorem nothing {ls : List Nat} (bound : ∀ d ∈ ls, 0 < d ∧ d ≤ b) :
    fill b ls 0 = ⟨ls,0⟩ := by
  induction ls with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨⟨low,high⟩,tail⟩ := List.forall_mem_cons.mp bound
    rw [fill]
    simp only [(no_change low high).1,(no_change low high).2,ih tail]

theorem adverse (high : 3 ≤ b) : build b (exampleWeights b) = output b := by
  have q := (units high).1
  have cheap : slots b b + (quarter b-1) = quarter b := by
    rw [slots,Nat.sub_self,Nat.pow_zero];omega
  have live : fillOne b b (quarter b-1) = 2 := by
    rw [fillOne,cheap,quarter,slots,Nat.log2_two_pow];omega
  have no : left b b (quarter b-1) = 0 := by
    rw [left,cheap,live]
    exact Nat.sub_self _
  have tail : ∀ d ∈ 2::rest b, 0 < d ∧ d ≤ b := by
    rw [List.forall_mem_cons]
    refine ⟨by omega,?_⟩
    intro d mem
    have := range high d mem
    omega
  rw [build,initial high]
  change (fill b (b::2::rest b) (quarter b-1)).depths = _
  rw [fill]
  simp only [live,no,nothing tail,output]

theorem active (high : 3 ≤ b) : ∀ d ∈ cheap b, 0 < d ∧ d ≤ b := by
  intro d mem
  simp only [cheap,run,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_range'_1] at mem
  omega

theorem feasible (high : 3 ≤ b) :
    PM.Complete (exampleWeights b).length b (cheap b) := by
  refine ⟨by simp [exampleWeights,rest,cheap],active high,?_⟩
  rw [PM.occupancy (active high)]
  have sum := series (b := b) (b-2) 1 (by omega)
  have total : slots b 1 * 2 = 2^b := by have := units high;omega
  rw [cheap,PM.area_cons,PM.area_cons,PM.area,List.map_append,List.sum_append]
  change 2^(b-b)+(slots b 1+(PM.area b (run b)+(2^(b-b)+0))) = _
  change PM.area b (run b)+2 = slots b 1 at sum
  rw [Nat.sub_self,Nat.pow_zero];omega

end RCompress.PrefixCode.Bid.Comb
