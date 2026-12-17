import RCompress.Algorithms.Reservation.UniformFrontier

namespace RCompress.LZ.Reservation

namespace Joint

def rate (h p d : Nat) :=
  let a := speed h p d
  (a*a+(a-d)-1)/(a-d)

def threshold (h p d : Nat) : Option Nat :=
  if d < speed h p d then some (rate h p d) else none

theorem thresholdIff {h p d r : Nat} (pos : 0 < d) :
    Uniform h p r d pos ↔ ∃ z, threshold h p d = some z ∧ z ≤ r := by
  rw [frontier,Feasible,threshold]
  split
  next room =>
    simp [rate,room,Nat.div_le_iff_le_mul
      (show 0 < speed h p d-d by omega)]
    omega
  next insufficient => simp [insufficient]

theorem tightGrid {h p d z : Nat} (pos : 0 < d) (hit : threshold h p d = some z) :
    Uniform h p z d pos ∧ ∀ r, r < z → ¬Uniform h p r d pos := by
  refine ⟨(thresholdIff pos).mpr ⟨_,hit,Nat.le_refl _⟩,?_⟩
  intro r less ok
  obtain ⟨j,a,b⟩ := (thresholdIff pos).mp ok
  cases Option.some.inj (hit.symm.trans a)
  omega

theorem unbounded {h p d : Nat} (pos : 0 < d) :
    threshold h p d = none ↔ ¬∃ r, Uniform h p r d pos := by
  constructor
  · rintro miss ⟨r,ok⟩
    obtain ⟨_,got,_⟩ := (thresholdIff pos).mp ok
    rw [miss] at got
    contradiction
  · intro no
    cases found : threshold h p d with
    | none => rfl
    | some r => exact False.elim (no ⟨r,(tightGrid pos found).1⟩)

end Joint

end RCompress.LZ.Reservation
