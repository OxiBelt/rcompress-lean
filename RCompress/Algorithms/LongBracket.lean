import RCompress.Cost.DirectDensity

namespace RCompress.Deflate.Describe.Number

def height (n : Nat) := (n+137)/138

def pureLong (n : Nat) : Counts := ⟨0,0,0,height n⟩

def Range (p : Prices) (w n : Nat) := w = 0 ∧ 0 < p 18 ∧ 11 ≤ n

instance (p : Prices) (w n : Nat) : Decidable (Range p w n) := by
  unfold Range;infer_instance

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem disabled (ok : Legal p w seed n c) (absent : ¬Range p w n) : c.t = 0 := by
  unfold Legal Counts.least at ok
  unfold Range at absent
  omega

theorem pure_valid (live : Range p w n) (seed : Bool) :
    Legal p w seed n (pureLong n) := by
  unfold Range at live
  simp [Legal,Counts.least,Counts.most,pureLong,height];omega

theorem pure_cost (p : Prices) (w n : Nat) :
    bill p w (pureLong n) = height n*(p 18+7) := by simp [bill,pureLong]

theorem before (ok : Legal p w seed n c) (inexpensive : p 18 ≤ 7) (earlier : c.t < n/138) :
    bill p w (pureLong n) < bill p w c := by
  have low := density ok
  have le : (height n-c.t)* (p 18+7) ≤ (height n-c.t)*14 :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.sub_mul] at le
  rw [pure_cost]
  change _ < shortPrice p w c+c.t*(p 18+7)
  unfold height at *
  omega

theorem after (p : Prices) (w : Nat) (enough : height n ≤ c.t) :
    bill p w (pureLong n) ≤ bill p w c := by
  rw [pure_cost]
  exact Nat.le_trans (Nat.mul_le_mul_right _ enough) (Nat.le_add_left _ _)

theorem bracket (ok : Legal p w seed n c) (inexpensive : p 18 ≤ 7) :
    c.t = n/138 ∨ bill p w (pureLong n) ≤ bill p w c := by
  rcases Nat.lt_trichotomy c.t (n/138) with h|h|h
  · exact Or.inr (Nat.le_of_lt (before ok inexpensive h))
  · exact Or.inl h
  · exact Or.inr (after p w (by unfold height;omega))

end RCompress.Deflate.Describe.Number
