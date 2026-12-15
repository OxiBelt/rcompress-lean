import RCompress.Cost.RepeatTradeCost

namespace RCompress.Deflate.Describe.Number

def Reduced (p : Prices) (w : Nat) (seed : Bool) (c : Counts) :=
  if shortWins p w then c.r < 5 else c.s < floor17 seed c+3

instance (p : Prices) (w : Nat) (seed : Bool) (c : Counts) : Decidable (Reduced p w seed c) := by
  unfold Reduced;split <;> infer_instance

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem fixed : Reduced p w seed c ↔ turns p w seed c = 0 := by
  unfold Reduced turns
  split <;> omega

theorem endpoint (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (c : Counts) :
    Reduced p w seed (batch p w seed n c) := by
  rw [Reduced,batch]
  unfold turns
  split
  next => dsimp;omega
  next =>
    simp only [floor17]
    split <;> omega

theorem normalize (ok : Legal p w seed n c) :
    let u := batch p w seed n c
    Legal p w seed n u ∧ Reduced p w seed u ∧ bill p w u ≤ bill p w c ∧
      u.d = c.d ∧ u.t = c.t := by
  have h : Legal p w seed n (batch p w seed n c) ∧ bill p w (batch p w seed n c) ≤ bill p w c := by
    by_cases no : turns p w seed c = 0
    · rw [settled no]
      exact ⟨ok,Nat.le_refl _⟩
    by_cases win : shortWins p w
    · exact left_many ok win (Nat.pos_of_ne_zero no)
    · exact right_many ok win (Nat.pos_of_ne_zero no)
  exact ⟨h.1,endpoint ..,h.2,by unfold batch;split <;> rfl,by unfold batch;split <;> rfl⟩

theorem covers (ok : Legal p w seed n c) :
    ∃ u, Legal p w seed n u ∧ (if shortWins p w then u.r ≤ 4 else u.s ≤ 3) ∧
      bill p w u ≤ bill p w c ∧ u.d = c.d ∧ u.t = c.t := by
  obtain ⟨v,s,l⟩ := normalize ok
  refine ⟨_,v,?_,l⟩
  unfold Reduced floor17 at s
  split at s <;> split <;> try contradiction
  · omega
  · split at s <;> omega

theorem retract (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (c : Counts) :
    batch p w seed n (batch p w seed n c) = batch p w seed n c :=
  settled (fixed.mp (endpoint ..))

end RCompress.Deflate.Describe.Number
