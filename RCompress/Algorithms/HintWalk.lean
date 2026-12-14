import RCompress.Cost.EarlyEntry

namespace RCompress.Container.Access

theorem positive {s : Region} {amount step : Nat}
    (hit : quoteEntry s = some (amount,step)) :
    (s.advance step).count+5 ≤ s.count := by
  have := charged_extent hit
  change s.count-step+5 ≤ s.count;omega

def check (s : Region) (k : Nat) : Option Nat :=
  if s.count = 0 then some k
  else match _hit : quoteEntry s with
    | none => none
    | some (cost,n) => if cost ≤ k then check (s.advance n) (k-cost) else none
termination_by s.count
decreasing_by have := positive _hit;omega

variable {s : Region} {w k left : Nat} {rs : List Row} {data : Bytes}

theorem check_valid (ok : Items rs data) (input : s.bytes = data) (k : Nat) :
    check s k = if volume rs ≤ k then some (k-volume rs) else none := by
  induction ok generalizing s k with
  | nil =>
    have eq : s.count = 0 := by rw [← Region.count_eq,input];rfl
    rw [check,ite_eq_left eq];simp [volume]
  | @cons r rs head tail entry _ ih =>
    have hit : quoteEntry s = some (r.charge,head.length) :=
      quote_ok ⟨_,_,entry,rfl,input⟩
    have := positive hit
    rw [check,ite_eq_right (by omega),hit,volume_cons]
    dsimp only
    split
    next fit =>
      rw [ih (Region.exact input).1]
      split <;> split <;> first | rfl | omega | (congr 1;omega)
    next no => rw [ite_eq_right (by omega)]

theorem necessary (ok : debit w s k = some left) : check s k = some left := by
  obtain ⟨rs,items,sum⟩ := debit_iff.mp ok
  rw [check_valid items rfl,ite_eq_left (by omega),show k-volume rs = left by omega]

end RCompress.Container.Access
