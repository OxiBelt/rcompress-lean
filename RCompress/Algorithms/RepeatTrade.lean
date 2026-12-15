import RCompress.Spec.RunCensusExact

namespace RCompress.Deflate.Describe.Number

/-- Replace five repeat-previous commands by three short zero commands. -/
def toShort (c : Counts) := {c with r := c.r-5, s := c.s+3}

/-- Up to five 16s for three 17s, spending only available slack at
    the lower end of the length interval. -/
def amount (n : Nat) (c : Counts) := min 5 (3 + (n-c.least)/3)

def toPrior (n : Nat) (c : Counts) := {c with r := c.r + amount n c, s := c.s-3}

def shortWins (p : Prices) (w : Nat) :=
  w = 0 ∧ 0 < p 17 ∧ (p 16 = 0 ∨ 3*(p 17+3) ≤ 5*(p 16+2))

instance (p : Prices) (w : Nat) : Decidable (shortWins p w) := by
  unfold shortWins;infer_instance

def floor17 (seed : Bool) (c : Counts) := if seed ∨ 0 < c.d+c.t then 0 else 1

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem left (ok : Legal p w seed n c) (prefer : shortWins p w) (many : 5 ≤ c.r) :
    Legal p w seed n (toShort c) ∧ bill p w (toShort c) ≤ bill p w c := by
  have pos : 0 < p 16 := by have := ok.2.2.2.2.2.1;omega
  have cheap := prefer.2.2.resolve_left (Nat.ne_of_gt pos)
  have cond : w = 0 := prefer.1
  have active := prefer.2.1
  constructor
  · simp only [Legal,Counts.least,Counts.most,toShort] at ok ⊢
    omega
  · have price : c.r*(p 16+2) = (c.r-5)*(p 16+2) + 5*(p 16+2) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel many]
    simp only [bill,toShort,Nat.add_mul]
    omega

theorem enough (ok : Legal p w seed n c) (many : 3 ≤ c.s) :
    (toPrior n c).least ≤ n ∧ n ≤ (toPrior n c).most := by
  obtain ⟨lo,hi,_⟩ := ok
  simp only [toPrior,amount,Counts.least,Counts.most] at lo hi ⊢
  omega

theorem right (ok : Legal p w seed n c) (prefer : ¬ shortWins p w)
    (many : floor17 seed c+3 ≤ c.s) :
    Legal p w seed n (toPrior n c) ∧ bill p w (toPrior n c) ≤ bill p w c := by
  have count : 3 ≤ c.s := by omega
  have pos : 0 < p 17 := by have := ok.2.2.2.2.2.2.1;omega
  have zero : w = 0 := by have := ok.2.2.2.1;omega
  have live : 0 < p 16 := Nat.pos_of_ne_zero (fun miss => prefer ⟨zero,pos,.inl miss⟩)
  have cost : 5*(p 16+2) < 3*(p 17+3) := Nat.lt_of_not_ge (fun le => prefer ⟨zero,pos,.inr le⟩)
  constructor
  · refine ⟨(enough ok count).1,(enough ok count).2,?_⟩
    simp only [Legal,toPrior] at ok ⊢
    unfold floor17 at many
    grind
  · have price : c.s*(p 17+3) = (c.s-3)*(p 17+3) + 3*(p 17+3) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel count]
    have pay := Nat.mul_le_mul_right (p 16+2) (show amount n c ≤ 5 from Nat.min_le_left ..)
    simp only [bill,toPrior,Nat.add_mul]
    omega

end RCompress.Deflate.Describe.Number
