import RCompress.Formats.Brotli.Scalars.ImageEquality

namespace RCompress.Brotli.Scalars

def Supported (m : Nat) := m ∈ ([1,128,2048,65536,2097152] : List Nat)

def stride (m : Nat) := min m 65536

def Allowed (m d : Nat) := m ≤ 65536 ∨ d < 32768 ∨ 2064384 ≤ d
instance (m d : Nat) : Decidable (Allowed m d) := by unfold Allowed;infer_instance

theorem sizes {m : Nat} (ok : Supported m) :
    0 < stride m ∧ stride m ∣ 65536 ∧ (m ∣ 65536 ∨ m = 2097152) := by
  simp [Supported] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> decide

theorem large {d : Nat} (lim : d < 2097152) (p : Parameter) :
    displacement p = d ↔ (d < 32768 ∨ 2064384 ≤ d) ∧ p.val = d%65536 := by
  constructor
  · rintro rfl
    exact ⟨(within p).2,(pulse p).symm⟩
  · intro hit
    unfold displacement;split <;> omega

theorem parameter {m d : Nat} (ok : Supported m) (short : d < m) (p : Parameter) :
    displacement p % m = d ↔ Allowed m d ∧ p.val % stride m = d % 65536 := by
  rcases (sizes ok).2.2 with low|rfl
  · have hi : m ≤ 65536 := Nat.le_of_dvd (by decide) low
    have eq := Nat.mod_mod_of_dvd (displacement p) low
    rw [pulse] at eq
    rw [← eq,stride,Nat.min_eq_left hi,Nat.mod_eq_of_lt (by omega : d < 65536)]
    exact (and_iff_right (show Allowed m d from .inl hi)).symm
  · rw [Nat.mod_eq_of_lt (within p).1,stride,Nat.min_eq_right (by decide),
      Nat.mod_eq_of_lt p.isLt,large short]
    simp [Allowed]

theorem start_lt {m d : Nat} (h : d < m) : d%65536 < stride m := by
  unfold stride
  omega

end RCompress.Brotli.Scalars
