import RCompress.Algorithms.Waves.MaskLadder

namespace RCompress.LZ.Wave.Local.Skip

def takeLevel (m cap : Nat) : List Level → Nat
  | [] => 0
  | x::xs => if x.span ≤ cap ∧ x.fields &&& m = 0 then x.span else takeLevel m cap xs

def Safe (p m cap k : Nat) := k ≤ cap ∧ Clear p m k

instance (p m cap k : Nat) : Decidable (Safe p m cap k) := by unfold Safe Clear;infer_instance

theorem Safe.shorter {p m cap k l : Nat} (ok : Safe p m cap k) (le : l ≤ k) :
    Safe p m cap l := ⟨Nat.le_trans le ok.1,Skip.shorter ok.2 le⟩

theorem safe_zero (p m cap : Nat) : Safe p m cap 0 := by
  simp [Safe,Clear,cover]

theorem picked (p m cap n : Nat) :
    let k := takeLevel m cap (ladder p n)
    Safe p m cap k ∧ (k = 0 ∨ ∃ j < n, k = 2^j) ∧ k < 2^n ∧
      ∀ l, Safe p m cap l → l < 2^n → l ≤ 2*k := by
  induction n with
  | zero =>
    simp only [ladder,takeLevel,Nat.pow_zero]
    exact ⟨safe_zero ..,.inl trivial,by decide,fun l _ small => by omega⟩
  | succ n ih =>
    rw [layers]
    change let k := if Safe p m cap (2^n) then 2^n else takeLevel m cap (ladder p n)
           Safe p m cap k ∧ (k = 0 ∨ ∃ j < n+1, k = 2^j) ∧ k < 2^(n+1) ∧
             ∀ l, Safe p m cap l → l < 2^(n+1) → l ≤ 2*k
    dsimp only
    have scale := Nat.two_pow_pos n
    rw [Nat.pow_succ]
    split
    next yes => exact ⟨yes,.inr ⟨n,by omega,rfl⟩,by omega,fun l _ le => by omega⟩
    next no =>
      obtain ⟨ok,form,small,best⟩ := ih
      refine ⟨ok,?_,by omega,?_⟩
      · rcases form with empty|⟨j,lt,eq⟩
        · exact .inl empty
        · exact .inr ⟨j,by omega,eq⟩
      · intro l good _
        exact best l good (Nat.lt_of_not_ge (fun high => no (good.shorter high)))

theorem maximal (p m cap n j : Nat) (lt : j < n) (safe : Safe p m cap (2^j)) :
    2^j ≤ takeLevel m cap (ladder p n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [layers,takeLevel]
    split
    next => exact Nat.pow_le_pow_right (by decide) (by omega)
    next none =>
      change ¬Safe p m cap (2^n) at none
      have diff : j ≠ n := by rintro rfl;contradiction
      exact ih (by omega)

end RCompress.LZ.Wave.Local.Skip
