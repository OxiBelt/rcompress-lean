import RCompress.Cost.CorrectionPrice

namespace RCompress.PrefixCode.Bid.Repair

variable {b h p : Nat} {xs ls ys : List Nat} {m : Move}

theorem choices (debt : 0 < h) (source : Source b xs)
    (shape : Witness b p xs ls) (over : PM.area b ls = 2^b+h)
    (candidate : Single b h xs ls m) :
    ∃ w, corrected b h xs ls = some w ∧
      PM.Complete xs.length b (finish b w) ∧
      PM.pathCost xs (finish b w) ≤ PM.pathCost xs ls + m.fee := by
  obtain ⟨w,hit,le⟩ := price debt candidate
  have fit := attainable shape.shape.1 shape.shape.2 over hit
  have proof := complete source fit
  exact ⟨w,hit,proof.1,Nat.le_trans proof.2 le⟩

theorem certificate (shape : Witness b p xs ls) (over : PM.area b ls = 2^b+h)
    (many : 2 ≤ xs.length) (rival : PM.Kraft xs.length b ys) :
    2^b*PM.pathCost xs ls + p*h ≤ 2^b*PM.pathCost xs ys := by
  have lower := shape.lower rival.size (fun _ h => ⟨rival.positive many h,rival.depth _ h⟩)
  have cap := Nat.mul_le_mul_left p rival.space
  rw [over,Nat.mul_add p] at lower
  omega

theorem certified (shape : Witness b p xs ls) (over : PM.area b ls = 2^b+h)
    (many : 2 ≤ xs.length) (rival : PM.Kraft xs.length b ys)
    {extra : Nat} (small : 2^b*extra < p*h + 2^b) :
    PM.pathCost xs ls + extra ≤ PM.pathCost xs ys := by
  have le := certificate shape over many rival
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := 2^b)
  rw [Nat.mul_add,Nat.mul_succ];omega

end RCompress.PrefixCode.Bid.Repair
