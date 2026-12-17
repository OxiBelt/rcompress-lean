import RCompress.Algorithms.Reservation.ForwardCursor

namespace RCompress.LZ.Reservation

namespace Plan

/-- Stop at the first missing row. Preserve the obstruction and
    the exact number of probes, without retaining the table. -/
structure Failure where
  atSize : Nat
  probes : Nat
  deriving DecidableEq, Repr

def step (p : Budget) (s : State) : Except Failure State :=
  let a := scan p s
  if a.index < s.rows.size then .ok (record s a)
  else .error ⟨s.rows.size,a.probes⟩

def Blocked (p : Budget) (f : Failure) :=
  (0 < f.atSize) ∧ (∃ xs, Valid p (f.atSize-1) xs) ∧
  (∀ v, f.atSize ≤ v → ¬∃ xs, Valid p v xs) ∧ f.probes+1 = 2*f.atSize

variable {p : Budget} {s t : State} {f : Failure}

theorem continued (ok : Good p s) (go : step p s = .ok t) :
    Good p t ∧ t.rows.size = s.rows.size+1 := by
  rw [step] at go
  split at go
  next hit =>
    cases go
    exact ⟨advance ok (inspected ok) hit,newer⟩
  next => contradiction

theorem stopped (ok : Good p s) (stop : step p s = .error f) :
    Blocked p f ∧ f.atSize = s.rows.size := by
  have ans := inspected ok
  have pos : 0 < s.rows.size := Nat.lt_of_le_of_lt (Nat.zero_le _) ok.inside
  rw [step] at stop
  split at stop
  next => contradiction
  next miss =>
    cases stop
    obtain ⟨xs,best,_⟩ := ok.valid (s.rows.size-1) (by omega)
    refine ⟨⟨pos,⟨xs,best.1⟩,?_,?_⟩,rfl⟩
    · rintro v le ⟨ys,valid⟩
      exact dead pos ok.discarded ans miss (monotoneExistence valid le)
    · dsimp only
      rw [ans.charge,ite_eq_right miss]
      have := ans.bound
      have := ans.first
      have := ok.accounting
      omega

end Plan

end RCompress.LZ.Reservation
