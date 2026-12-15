import RCompress.Experiments.BidComb

namespace RCompress.PrefixCode.Bid.Comb
open Dual

variable {b d p : Nat}

theorem series (n j : Nat) (endAt : j+n+1 = b) :
    PM.area b (List.range' (j+1) n) + 2 = slots b j := by
  induction n generalizing j with
  | zero =>
    rw [List.range'_zero,slots,show b-j = 1 by omega]
    simp [PM.area]
  | succ n ih =>
    have next := ih (j+1) (by omega)
    rw [List.range'_succ,PM.area_cons,twice (by omega : j < b)]
    change slots b (j+1) + _ + _ = _
    omega

theorem tail (high : 3 ≤ b) : PM.area b (rest b) = 2*quarter b := by
  have sum := series (b := b) (b-2) 1 (by omega)
  have same : PM.area b (run b) + 2 = slots b 1 := sum
  rw [rest,PM.area,List.map_append,List.sum_append]
  change PM.area b (run b) + (2^(b-(b-1))+0) = _
  rw [show b-(b-1) = 1 by omega,← (units high).2.2.1]
  exact same

theorem level (low : 2 ≤ d) (room : d ≤ b) (first : 2^b ≤ p) (last : p < 2*2^b) :
    choose b p (slots b d) = d := by
  have active : 0 < slots b d := Nat.two_pow_pos _
  have eq : atLevel (slots b d) d = 2^b := by
    rw [atLevel,slots,Nat.mul_comm,Nat.pow_sub_mul_pow _ room]
  have next : atLevel (slots b d) (d+1) = 2*2^b := by
    rw [← eq,atLevel,atLevel,Nat.pow_succ,Nat.mul_comm (2^d),Nat.mul_assoc]
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro large
    have := ((selected active (by omega : 2 ≤ d+1)).mp large).2
    omega
  · exact (selected active low).mpr ⟨room,eq.symm ▸ first⟩

theorem fixed (high : 3 ≤ b) (l : 2^b ≤ p) (r : p < 2*2^b) :
    vector b p ((rest b).map (slots b)) = rest b := by
  simp only [vector,List.map_map]
  have eq : ∀ k ∈ rest b, choose b p (slots b k) = id k := by
    intro k mem
    obtain ⟨lo,hi⟩ := range high k mem
    exact level lo (by omega) l r
  exact (List.map_congr_left eq).trans (List.map_id _)

theorem pivot (high : 3 ≤ b) :
    vector b (cut b-1) (exampleWeights b) = over b ∧
    vector b (cut b) (exampleWeights b) = under b := by
  obtain ⟨s,_,_,lo,hi⟩ := units high
  have old : choose b (cut b-1) (head b) = 1 := by
    have start := (bounds (by omega : 0 < b) (cut b-1) (head b)).1
    have need := selected (b := b) (p := cut b-1) (f := head b)
      (by rw [head];omega) (by decide : 2 ≤ 2)
    rw [show atLevel (head b) 2 = cut b by rfl] at need
    have := Nat.two_pow_pos b
    omega
  have now : choose b (cut b) (head b) = 2 := by
    have live : 0 < head b := by unfold head;omega
    have hit : 2 ≤ choose b (cut b) (head b) :=
      (selected live (by decide : 2 ≤ 2)).mpr ⟨by omega,Nat.le_refl _⟩
    have eq := selected (b := b) (p := cut b) live (by decide : 2 ≤ 3)
    change _ ↔ _ ∧ 8*head b ≤ 4*head b at eq
    omega
  have a : choose b (cut b-1) 1 = b := top (by decide) (by omega) (by simpa [atLevel] using lo)
  have z : choose b (cut b) 1 = b := top (by decide) (by omega) (by simp [atLevel];omega)
  have left := fixed high lo (by omega)
  have right := fixed high (by omega : 2^b ≤ cut b) hi
  unfold vector at *
  simp only [exampleWeights,List.map_cons,a,z,left,right,old,now,over,under,and_self]

end RCompress.PrefixCode.Bid.Comb
