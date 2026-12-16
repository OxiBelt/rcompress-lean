import RCompress.Algorithms.Waves.CoverMasks

namespace RCompress.LZ.Wave.Local.Skip

theorem append (p a b : Nat) :
    cover p (a+b) = cover p a ||| (cover p b >>> a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,meaning,meaning,meaning]
  constructor
  · rintro ⟨j,lt,set⟩
    by_cases small : j < a
    · exact .inl ⟨j,small,set⟩
    · exact .inr ⟨j-a,by omega,by rwa [show j-a+(a+i) = j+i by omega]⟩
  · rintro (⟨j,lt,set⟩|⟨j,lt,set⟩)
    · exact ⟨j,by omega,set⟩
    · exact ⟨j+a,by omega,by rwa [Nat.add_assoc]⟩

theorem bounded {p w : Nat} (ok : p < 2^w) (n : Nat) : cover p n < 2^w := by
  apply Nat.lt_of_not_ge
  intro ge
  obtain ⟨i,lo,hit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow ge
  obtain ⟨j,_,set⟩ := (meaning p n i).mp hit
  have bound : p < 2^(j+i) :=
    Nat.lt_of_lt_of_le ok (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow bound] at set
  contradiction

structure Level where
  span : Nat
  fields : Nat
  deriving Repr, BEq

def ladder (p : Nat) : Nat → List Level
  | 0 => []
  | n+1 =>
    let old := ladder p n
    let next := match old with
      | [] => ⟨1,p⟩
      | h::_ => ⟨h.span+h.span,h.fields ||| (h.fields >>> h.span)⟩
    next :: old

theorem layers (p n : Nat) :
    ladder p (n+1) = ⟨2^n,cover p (2^n)⟩ :: ladder p n := by
  induction n with
  | zero => simp [ladder,cover]
  | succ n ih =>
    rw [ladder,ih]
    simp only [Nat.pow_succ,Nat.mul_two,append]

theorem space (p n : Nat) : (ladder p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layers,List.length_cons,ih]

theorem width {p w : Nat} (ok : p < 2^w) (n : Nat) :
    ∀ x ∈ ladder p n, x.fields < 2^w := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [layers,List.forall_mem_cons]
    exact ⟨bounded ok _,ih⟩

end RCompress.LZ.Wave.Local.Skip
