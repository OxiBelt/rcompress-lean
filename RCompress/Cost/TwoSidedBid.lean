import RCompress.Algorithms.BidAlternative

namespace RCompress.PrefixCode.Bid.Repair

variable {b : Nat} {xs ls : List Nat} {m : Move}

theorem safe (b : Nat) (xs : List Nat) :
    PM.pathCost xs (both b xs) ≤ PM.pathCost xs (build b xs) := by
  rw [both]
  cases trial b xs with
  | none => exact Nat.le_refl _
  | some ys => rw [prefer];split <;> omega

theorem against (hit : trial b xs = some ls) :
    PM.pathCost xs (both b xs) ≤ PM.pathCost xs ls := by
  rw [both,hit,prefer]
  split <;> omega

theorem quality (src : Source b xs) (rival : PM.Kraft xs.length b ls) :
    PM.pathCost xs (both b xs) < PM.pathCost xs ls + peak xs :=
  Nat.lt_of_le_of_lt (safe ..) (bounded src rival)

theorem covers (src : Source b xs) (live : 0 < excess b xs)
    (edit : Single b (excess b xs) xs (previous b xs) m) :
    PM.pathCost xs (both b xs) ≤ PM.pathCost xs (previous b xs) + m.fee := by
  obtain ⟨w,hit,_,le⟩ := choices live src (before src) (over src) edit
  have exact : trial b xs = some (finish b w) := Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩
  exact Nat.le_trans (against exact) le

theorem closed (src : Source b xs)
    (bound : 2^b*PM.pathCost xs (both b xs) <
      2^b*PM.pathCost xs (previous b xs) + Bid.price b xs * excess b xs + 2^b)
    (rival : PM.Kraft xs.length b ls) :
    PM.pathCost xs (both b xs) ≤ PM.pathCost xs ls := by
  have lower := certificate (before src) (over src) src.size rival
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := 2^b)
  rw [Nat.mul_succ];omega

end RCompress.PrefixCode.Bid.Repair
