import RCompress.Algorithms.GuardRank

namespace RCompress.Deflate.Screen.Residual

instance (s : Meter) : Decidable (Form s) :=
  decidable_of_iff
    (7*s.n ≤ s.sum ∧ s.sum ≤ 10*s.n ∧ s.sum+1 ≠ 10*s.n ∧ s.phase < 8 ∧
      (s.sum < 7*s.n+3 → s.sum ≤ 8*s.n ∧ s.phase = 1+(s.sum-7*s.n)))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
     fun h => ⟨h.low,h.high,h.gap,h.small,h.pure⟩⟩

def validSlot (i : Nat) := decide (Form (representativeAt i) ∧ number (representativeAt i) = i)

def validForm (s : Meter) :=
  if Form s then decide (number s < size ∧ key (representativeAt (number s)) = key s)
  else true

def row (n : Nat) := (List.range (3*n+1)).all fun u =>
  (List.range 8).all fun r => validForm ⟨n,7*n+u,r⟩

set_option maxRecDepth 4096 in
theorem everySlot : (List.range size).all validSlot = true := by decide +kernel

theorem everyForm : (List.range 13).all row = true := by decide +kernel

theorem slot {i : Nat} (small : i < size) :
    Form (representativeAt i) ∧ number (representativeAt i) = i :=
  of_decide_eq_true (List.all_eq_true.mp everySlot i (List.mem_range.mpr small))

variable {s t : Meter}

theorem covered (ok : Form s) : number s < size ∧ key (representativeAt (number s)) = key s := by
  have low := ok.low
  have high := ok.high
  by_cases short : s.n < 13
  · have first := List.all_eq_true.mp everyForm _ (List.mem_range.mpr short)
    have next := List.all_eq_true.mp first (s.sum-7*s.n) (List.mem_range.mpr (by omega))
    have hit := List.all_eq_true.mp next _ (List.mem_range.mpr ok.small)
    rw [Nat.add_sub_of_le low,validForm,ite_eq_left ok] at hit
    exact of_decide_eq_true hit
  · have dead : key s = .dead := by
      rw [key,ite_eq_right (by unfold Variable;omega),ite_eq_right (by unfold Stopping;omega)]
    unfold number
    rw [dead]
    exact ⟨by decide,by decide⟩

theorem sameIndex (a : Form s) (b : Form t) :
    number s = number t ↔ Matches s t := by
  rw [exact a b]
  constructor
  · intro h
    have := (covered a).2
    rw [h,(covered b).2] at this
    exact this.symm
  · intro h;rw [number,number,h]

end RCompress.Deflate.Screen.Residual
