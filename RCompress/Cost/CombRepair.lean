import RCompress.Cost.TwoSidedBid
import RCompress.Cost.CombSharp

namespace RCompress.PrefixCode.Bid.Repair
open Dual

variable {b : Nat}

theorem at_end (high : 3 ≤ b) (ds : List Nat) :
    ∃ m, Single b 1 ((ds.map (slots b)) ++ [2]) (ds++[b-1]) m ∧ m.fee = 2 := by
  induction ds with
  | nil =>
    refine ⟨_,.now (show b-1 < b by omega) (Nat.le_refl b) ?_,?_⟩
    · simp [slots,show b-(b-1) = 1 by omega]
    · simp [show b-(b-1) = 1 by omega]
  | cons d ds ih =>
    obtain ⟨m,ok,eq⟩ := ih
    exact ⟨_,.skip _ _ ok,eq⟩

theorem available_comb (high : 3 ≤ b) :
    ∃ m, Single b 1 (Comb.exampleWeights b) (Comb.over b) m ∧ m.fee = 2 := by
  obtain ⟨m,hit,eq⟩ := at_end high (Comb.run b)
  have last : slots b (b-1) = 2 := by rw [slots,show b-(b-1) = 1 by omega]
  simp only [Comb.exampleWeights,Comb.over,Comb.rest,List.map_append,List.map_cons,
    List.map_nil,last]
  exact ⟨_,.skip _ _ (.skip _ _ hit),eq⟩

theorem resolves (high : 3 ≤ b) :
    PM.pathCost (Comb.exampleWeights b) (both b (Comb.exampleWeights b)) =
      PM.pathCost (Comb.exampleWeights b) (Comb.cheap b) := by
  have source := Comb.ready high
  have pre : previous b (Comb.exampleWeights b) = Comb.over b := by
    rw [previous,Comb.position high,(Comb.pivot high).1]
  have need : excess b (Comb.exampleWeights b) = 1 := by
    rw [excess,pre,(Comb.area high).1,Nat.add_sub_cancel_left]
  obtain ⟨m,hit,fee⟩ := available_comb high
  rw [← pre,← need] at hit
  have better := covers source (by omega) hit
  rw [pre,fee,← Comb.cost high] at better
  exact Nat.le_antisymm better (Comb.optimum high (full source).kraft)

end RCompress.PrefixCode.Bid.Repair
