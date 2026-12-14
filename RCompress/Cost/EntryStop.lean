import RCompress.Algorithms.EntryDebit

namespace RCompress.Container.Access

def calls (w : Nat) (s : Region) (k : Nat) : Nat :=
  if s.count = 0 then 0
  else match _hit : next w s with
    | none => 1
    | some (r,n) => if r.charge ≤ k then 1+calls w (s.advance n) (k-r.charge) else 1
termination_by s.count
decreasing_by have := progress _hit;omega

theorem bound (w : Nat) (s : Region) (k : Nat) : calls w s k ≤ (s.count+4)/5 := by
  rw [calls]
  split
  · omega
  · split
    next => omega
    next row n hit =>
      split
      · have := bound w (s.advance n) (k-row.charge)
        have := progress hit
        omega
      · omega
termination_by s.count
decreasing_by have := progress (by assumption);omega

def visits (k : Nat) : List Row → Nat
  | [] => 0
  | r::rs => if r.charge ≤ k then 1 + visits (k-r.charge) rs else 1

theorem matched {s : Region} {xs : Bytes} {rs : List Row}
    (ok : Items rs xs) (input : s.bytes = xs) (w k : Nat) :
    calls w s k = visits k rs := by
  induction ok generalizing s k with
  | nil =>
    have eq : s.count = 0 := by rw [← Region.count_eq,input];rfl
    rw [calls,ite_eq_left eq];rfl
  | @cons row rs head rest one _ ih =>
    have hit : next w s = some (row,head.length) := next_iff.mpr ⟨_,_,one,rfl,input⟩
    have := progress hit
    rw [calls,ite_eq_right (by omega),hit,visits]
    simp only [ih (Region.exact input).1]

/-- Exactly the positions in range whose preceding prefix is affordable
    are consulted. This includes the first over-budget entry. -/
theorem visited (k i : Nat) (rs : List Row) :
    i < visits k rs ↔ i < rs.length ∧ volume (rs.take i) ≤ k := by
  induction rs generalizing k i with
  | nil => simp [visits]
  | cons r rs ih =>
    cases i with
    | zero => rw [visits];simp [volume];split <;> omega
    | succ i =>
      rw [visits,List.take_succ_cons,volume_cons,List.length_cons]
      have := ih (k-r.charge) i
      split <;> omega

end RCompress.Container.Access
