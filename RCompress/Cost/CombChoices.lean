import RCompress.Cost.CombThreshold

namespace RCompress.PrefixCode.Bid.Comb
open Dual

variable {b p : Nat} {xs : List Nat}

theorem area (high : 3 ≤ b) : PM.area b (over b) = 2^b+1 ∧
    PM.area b (under b) + (quarter b-1) = 2^b := by
  obtain ⟨m,total,half,_⟩ := units high
  simp only [over,under,PM.area_cons,tail high,Nat.sub_self,Nat.pow_zero]
  change 1 + (slots b 1 + _) = _ ∧ 1+(quarter b+_)+_ = _
  omega

theorem position (high : 3 ≤ b) : price b (exampleWeights b) = cut b := by
  have ok := ready high
  obtain ⟨lo,hi⟩ := pivot high
  obtain ⟨first,next⟩ := area high
  have current : need b (cut b) (exampleWeights b) ≤ 2^b := by
    rw [← used_eq,hi];omega
  have prev : 2^b < need b (cut b-1) (exampleWeights b) := by
    rw [← used_eq,lo,first];omega
  have le := (threshold ok _).mp (decide_eq_true current)
  apply Nat.le_antisymm le
  apply Nat.le_of_not_gt
  intro small
  have := downward b ok.weights (show price b (exampleWeights b) ≤ cut b-1 by omega)
  have := fits ok
  omega

theorem frozen (eq : vector b p xs = vector b (p+1) xs) (g : Nat) :
    mix b p xs g = ⟨vector b p xs,g⟩ := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨same,tail⟩ := List.cons.inj eq
    have no : rebate b p f = 0 := by rw [rebate,same,Nat.sub_self]
    rw [mix,no,ite_eq_left (Nat.zero_le _),Nat.sub_zero,ih tail]
    rfl

theorem initial (high : 3 ≤ b) :
    first b (exampleWeights b) = ⟨under b,quarter b-1⟩ := by
  obtain ⟨m,_,half,_,_⟩ := units high
  have positive : 0 < cut b := by rw [cut,head];omega
  have amount : 2^b - need b (cut b) (exampleWeights b) = quarter b-1 := by
    rw [← used_eq,(pivot high).2];have := (area high).2;omega
  rw [first,position high]
  rw [ite_eq_right (Nat.ne_of_gt positive),amount]
  let p := cut b-1
  have eq : p+1 = cut b := Nat.sub_add_cancel positive
  have a : vector b p (exampleWeights b) = over b := (pivot high).1
  have z : vector b (p+1) (exampleWeights b) = under b := by rw [eq];exact (pivot high).2
  obtain ⟨one,more⟩ := List.cons.inj a
  obtain ⟨start,more'⟩ := List.cons.inj z
  obtain ⟨top,left⟩ := List.cons.inj more
  obtain ⟨second,right⟩ := List.cons.inj more'
  have rebate1 : rebate b p 1 = 0 := by rw [rebate,one,start,Nat.sub_self]
  have rebate2 : rebate b p (head b) = quarter b := by
    rw [rebate,top,second,half]
    change 2*quarter b-quarter b = _
    omega
  have later : vector b p ((rest b).map (slots b)) = vector b (p+1) ((rest b).map (slots b)) :=
    left.trans right.symm
  change mix b p (exampleWeights b) (quarter b-1) = _
  simp only [exampleWeights,mix,rebate1,rebate2,ite_eq_left (Nat.zero_le _),
    Nat.sub_zero,ite_eq_right (show ¬quarter b ≤ quarter b-1 by omega),one,second,
    frozen later]
  exact congrArg (fun ys => Assignment.mk (b::2::ys) (quarter b-1)) left

end RCompress.PrefixCode.Bid.Comb
