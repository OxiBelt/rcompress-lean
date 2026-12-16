import RCompress.Formats.Brotli.Reference.WindowPrice

namespace RCompress.Brotli.Singleton
open Wire Encode

variable {d : Nat} {c : Choice}

theorem shortest (room : d ≤ wideMax) (ok : c.Valid d) : (choose d).price ≤ c.price := by
  have valid := ok.2
  have lo := valid.2.2.2
  rw [charge,Choice.price]
  cases h : c.window.large with
  | false =>
    rw [h] at valid
    have minimum := optimal valid
    rw [ite_eq_left (regularLow valid).2.2]
    exact Nat.add_le_add ((windowCharge c.window).1 h) minimum
  | true =>
    rw [h] at valid
    obtain ⟨small,fit⟩ := wideLow valid
    rw [(windowCharge c.window).2 h]
    split
    next ordinary =>
      have better := meetBudget lo (by omega) (fitsRegular ordinary small fit)
      omega
    next larger =>
      have high : 240 < d := Nat.lt_of_le_of_lt (by decide : 240 ≤ ordinaryMax) (by omega)
      exact Nat.add_le_add_left (wideOptimal high room valid) _

theorem resource (lo : 0 < d) (hi : d ≤ wideMax) :
    (choose d).price ≤ 82 ∧ (d ≤ ordinaryMax → (choose d).price ≤ 35) := by
  rw [charge]
  split
  next yes =>
    have bound : ordinaryPrice d ≤ 34 := (standard d lo yes).2
    omega
  next => have := (largeCode lo hi).2;omega

def Candidate (d : Nat) (n : Nat) := ∃ c, Choice.Valid c d ∧ c.price = n

theorem optimum (lo : 0 < d) (hi : d ≤ wideMax) :
    Candidate d (choose d).price ∧ ∀ n, Candidate d n → (choose d).price ≤ n := by
  refine ⟨⟨_,selection lo hi,rfl⟩,?_⟩
  rintro n ⟨a,h,rfl⟩
  exact shortest hi h

end RCompress.Brotli.Singleton
