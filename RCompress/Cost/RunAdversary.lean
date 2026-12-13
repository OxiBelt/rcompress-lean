import RCompress.Cost.RentThreshold

namespace RCompress.Online

/-- At the jth available group a deterministic policy sees the
    previous decisions and the fact that this group exists. Its
    decisions along the unique still-continuing path form a sequence. -/
def uses (policy : Nat → Bool) (n : Nat) := ((List.range n).filter policy).length

def loss (A D : Nat) (policy : Nat → Bool) (n : Nat) :=
  let b := uses policy n
  D*(n-b) + if b = 0 then 0 else A

theorem pivot (policy : Nat → Bool) (n : Nat) :
    uses policy n = 0 ∨ ∃ t < n, uses policy (t+1) = 1 := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rcases ih with empty|⟨t,smaller,hit⟩
    · cases taken : policy n
      · left;simp [uses,List.range_succ,taken] at empty ⊢;exact empty
      · right;refine ⟨n,by omega,?_⟩
        simp [uses,List.range_succ,taken] at empty ⊢;exact empty
    · exact .inr ⟨t,by omega,hit⟩

variable {A D : Nat}

/-- The denominator is positive and the upper ratio is achieved
    against every deterministic rule in this information model. -/
theorem adversary (a : 0 < A) (d : 0 < D) (policy : Nat → Bool) :
    let r := rate A D (threshold A D)
    ∃ m, 0 < m ∧ r.numerator * oracle A D m ≤ loss A D policy m * r.denominator := by
  dsimp only
  rcases pivot policy (2*A) with none | ⟨t,_,hit⟩
  · refine ⟨2*A,by omega,?_⟩
    have cap := strict a d
    have rich : 2*A ≤ D*(2*A) := Nat.le_mul_of_pos_left _ d
    rw [loss]
    rw [none,Nat.sub_zero,ite_eq_left rfl,Nat.add_zero]
    calc
      _ ≤ 2*(rate A D (threshold A D)).denominator*A :=
        Nat.mul_le_mul (Nat.le_of_lt cap) (Nat.min_le_left ..)
      _ = 2*A*(rate A D (threshold A D)).denominator := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ rich
  · refine ⟨t+1,by omega,?_⟩
    simp only [loss,hit,Nat.add_sub_cancel,show (1 : Nat) ≠ 0 by decide,↓reduceIte]
    exact minimax a d t

theorem critical (a : 0 < A) (d : 0 < D) (policy : Nat → Bool) :
    let r := rate A D (threshold A D)
    ∃ m, 0 < oracle A D m ∧
      excess A D (threshold A D) m * r.denominator ≤ oracle A D m * r.numerator ∧
      oracle A D m * r.numerator ≤ loss A D policy m * r.denominator := by
  obtain ⟨m,pos,worst⟩ := adversary a d policy
  exact ⟨m,Nat.lt_min.mpr ⟨a,Nat.mul_pos d pos⟩,guarantee ..,by rw [Nat.mul_comm];exact worst⟩

end RCompress.Online
