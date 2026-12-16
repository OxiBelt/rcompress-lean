import RCompress.Formats.Brotli.Scalars.StableTags

namespace RCompress.Brotli.Scalars

abbrev Parameter := Fin 65536

/-- Represent a signed 16-bit displacement in the largest scalar ring. -/
def displacement (p : Parameter) : Nat :=
  if p.val < 32768 then p.val else 2097152+p.val-65536

theorem within (p : Parameter) :
    displacement p < 2097152 ∧ (displacement p < 32768 ∨ 2064384 ≤ displacement p) := by
  unfold displacement;split <;> omega

theorem pulse (p : Parameter) : displacement p % 65536 = p.val := by
  unfold displacement;split <;> omega

theorem distinct {p q : Parameter} : displacement p = displacement q ↔ p = q := by
  constructor
  · intro eq
    apply Fin.ext
    rw [← pulse p,eq,pulse]
  · exact congrArg _

theorem limited (p : Parameter) : addend p.val % 2097152 = displacement p := by
  unfold addend displacement
  split <;> split <;> omega

theorem divides (xs : Bytes) : modulus xs ∣ 2097152 := by
  have h := options xs
  generalize modulus xs = n at *
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem agree (p : Parameter) (xs : Bytes) :
    move (displacement p) xs = move (addend p.val) xs := by
  have mod := Nat.mod_mod_of_dvd (addend p.val) (divides xs)
  rw [limited] at mod
  rw [← reduce (displacement p),mod,reduce]

end RCompress.Brotli.Scalars
