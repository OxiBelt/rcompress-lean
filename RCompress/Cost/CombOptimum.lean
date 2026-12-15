import RCompress.Cost.CombFill

namespace RCompress.PrefixCode.Bid.Comb
open Dual

variable {b p : Nat}

theorem cost_append {a c : List Nat} (xs ys : List Nat) (same : a.length = c.length) :
    PM.pathCost (a++xs) (c++ys) = PM.pathCost a c + PM.pathCost xs ys := by
  induction a generalizing c with
  | nil => simp [show c = [] from List.length_eq_zero_iff.mp same.symm,PM.pathCost]
  | cons x rest ih =>
    cases c with
    | nil => contradiction
    | cons y cs =>
      rw [List.cons_append,List.cons_append,PM.path_cons,PM.path_cons,
        ih (Nat.succ.inj same),Nat.add_assoc]

theorem cost (high : 3 ≤ b) :
    PM.pathCost (exampleWeights b) (cheap b) =
      PM.pathCost (exampleWeights b) (over b) + 2 := by
  have same : ((run b).map (slots b)).length = (run b).length := List.length_map _
  have final : slots b (b-1) = 2 := by rw [slots,show b-(b-1) = 1 by omega]
  simp only [exampleWeights,cheap,over,rest,List.map_append,List.map_cons,List.map_nil,
    PM.path_cons,cost_append _ _ same,final];omega

theorem neighboring {xs : List Nat} (depth : 0 < b) (pos : Positive xs) (p : Nat) :
    Witness b (p+1) xs (vector b p xs) := by
  induction xs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨live,more⟩ := List.forall_mem_cons.mp pos
    exact .step (stable depth live (Nat.le_succ _) (Nat.le_refl _)) (ih more)

theorem optimum (high : 3 ≤ b) {ls : List Nat} (other : PM.Kraft (exampleWeights b).length b ls) :
    PM.pathCost (exampleWeights b) (cheap b) ≤ PM.pathCost (exampleWeights b) ls := by
  have src := ready high
  have bid := neighboring src.depth src.weights (cut b-1)
  have top := units high
  have pos : 0 < cut b := by have := Nat.two_pow_pos b;omega
  rw [Nat.sub_add_cancel pos,(pivot high).1] at bid
  have bound := bid.lower other.size (fun _ h => ⟨other.positive src.size h,other.depth _ h⟩)
  have cap := Nat.mul_le_mul_left (cut b) other.space
  rw [(area high).1,Nat.mul_succ] at bound
  have pricey : 2^b < cut b := by omega
  rw [cost high]
  have step : PM.pathCost (exampleWeights b) (over b) + 1 < PM.pathCost (exampleWeights b) ls := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^b)
    rw [Nat.mul_succ]
    omega
  exact step

theorem error_eq (high : 3 ≤ b) :
    PM.pathCost (exampleWeights b) (build b (exampleWeights b)) + b =
      PM.pathCost (exampleWeights b) (cheap b) + peak (exampleWeights b) := by
  rw [adverse high,cost high,largest high]
  simp only [exampleWeights,over,output,PM.path_cons];omega

end RCompress.PrefixCode.Bid.Comb
