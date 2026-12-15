import RCompress.Algorithms.RepeatTrade

namespace RCompress.Deflate.Describe.Number

def turns (p : Prices) (w : Nat) (seed : Bool) (c : Counts) :=
  if shortWins p w then c.r / 5 else (c.s - floor17 seed c) / 3

def batch (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (c : Counts) :=
  let k := turns p w seed c
  if shortWins p w then {c with r := c.r-5*k, s := c.s+3*k}
  else {c with r := c.r+min (5*k) (3*k+(n-c.least)/3), s := c.s-3*k}

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem settled (eq : turns p w seed c = 0) : batch p w seed n c = c := by
  simp [batch,eq]

theorem left_many (ok : Legal p w seed n c) (win : shortWins p w)
    (live : 0 < turns p w seed c) :
    Legal p w seed n (batch p w seed n c) ∧
      bill p w (batch p w seed n c) ≤ bill p w c := by
  let k := turns p w seed c
  have eq : k = c.r / 5 := by rw [show k = turns p w seed c by rfl,turns,ite_eq_left win]
  have count : 5*k ≤ c.r := by omega
  have pos : 0 < p 16 := by have := ok.2.2.2.2.2.1;change 0 < k at live;omega
  have cheap := win.2.2.resolve_left (Nat.ne_of_gt pos)
  have bound := Nat.mul_le_mul_left k cheap
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm k 3,Nat.mul_comm k 5] at bound
  have cost : c.r*(p 16+2) = (c.r-5*k)*(p 16+2) + 5*k*(p 16+2) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel count]
  have zero := win.1
  have act := win.2.1
  rw [batch]
  rw [ite_eq_left win]
  constructor
  · simp only [Legal,Counts.least,Counts.most] at ok ⊢
    unfold k at eq
    omega
  · simp only [bill,Nat.add_mul]
    unfold k at *
    omega

theorem right_many (ok : Legal p w seed n c) (win : ¬ shortWins p w)
    (live : 0 < turns p w seed c) :
    Legal p w seed n (batch p w seed n c) ∧
      bill p w (batch p w seed n c) ≤ bill p w c := by
  let k := turns p w seed c
  have eq : k = (c.s-floor17 seed c)/3 := by rw [show k = turns p w seed c by rfl,turns,ite_eq_right win]
  change 0 < k at live
  have count : 3*k ≤ c.s := by omega
  have pos : 0 < p 17 := by have := ok.2.2.2.2.2.2.1;omega
  have zero : w = 0 := by have := ok.2.2.2.1;omega
  have active : 0 < p 16 := Nat.pos_of_ne_zero (fun miss => win ⟨zero,pos,.inl miss⟩)
  have cheap : 5*(p 16+2) ≤ 3*(p 17+3) :=
    Nat.le_of_lt (Nat.lt_of_not_ge (fun le => win ⟨zero,pos,.inr le⟩))
  have bound := Nat.mul_le_mul_left k cheap
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm k 3,Nat.mul_comm k 5] at bound
  have cost : c.s*(p 17+3) = (c.s-3*k)*(p 17+3) + 3*k*(p 17+3) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel count]
  rw [batch]
  rw [ite_eq_right win]
  constructor
  · simp only [Legal,Counts.least,Counts.most] at ok ⊢
    have enough : seed = true ∨ 0 < c.d+(c.s-3*k)+c.t := by
      by_cases yes : seed = true
      · exact Or.inl yes
      · right
        by_cases supply : 0 < c.d+c.t
        · omega
        · rw [floor17,ite_eq_right (by simp [yes,supply])] at eq
          omega
    unfold k at eq live enough count
    refine ⟨by omega,by omega,enough.imp_right Or.inr,Or.inl zero,ok.2.2.2.2.1,
      Or.inr active,Or.inr pos,ok.2.2.2.2.2.2.2⟩
  · have pay := Nat.mul_le_mul_right (p 16+2)
      (show min (5*k) (3*k+(n-c.least)/3) ≤ 5*k from Nat.min_le_left ..)
    simp only [bill,Nat.add_mul]
    unfold k at *
    omega

end RCompress.Deflate.Describe.Number
