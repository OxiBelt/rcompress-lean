import RCompress.Cost.TailBand

namespace RCompress.Brotli.Distances

def Physical (p : Distances) := p.postBits ≤ 3 ∧ p.direct ≤ 120

def endOf (p : Distances) (bits : Nat) :=
  let q := bits-p.postBits-2
  p.afterDirect + (edge q*p.scale + min p.scale (5*p.scale-p.direct-4))

def cutoff (p : Distances) (bits : Nat) :=
  if p.large then min p.alphabet (p.endOf bits) else p.alphabet

/-- Both decoder profiles retain the advertised alphabet size for
    symbol fields. Only the active part must fit this distance cap. -/
def legalAt (p : Distances) (bits code : Nat) :=
  code < p.alphabet ∧ (p.large = false ∨ code < p.afterDirect ∨
    p.fromExtra code (2^(p.bits code)-1) ≤ 2^bits-4)

instance (p : Distances) (bits code : Nat) : Decidable (p.legalAt bits code) := by
  unfold legalAt
  infer_instance

variable {p : Distances} {s bits : Nat}

theorem end_identity (hi : p.afterDirect ≤ s) :
    p.fromExtra s (2^(p.bits s)-1) + 5*p.scale =
      weight (p.row s)*p.scale + (s-p.afterDirect)%p.scale + p.direct + 1 := by
  have ge := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ p.row s / 2+1 by omega)
  have times := Nat.mul_le_mul_right (2^(p.row s / 2 + 1))
    (show 2 ≤ 2+p.row s%2 by omega)
  have eq : ((2+p.row s%2)*2^(p.row s/2+1) - 4 + (2^(p.row s/2+1) - 1)) + 5 =
      weight (p.row s) := by
    rw [weight,show 3+p.row s%2 = 2+p.row s%2+1 by omega,Nat.succ_mul]
    omega
  have lift := congrArg (· * p.scale) eq
  rw [Nat.add_mul] at lift
  rw [fromExtra,Distances.bits,ite_eq_right (Nat.not_lt_of_ge hi)]
  omega

theorem allowed_band (valid : p.Physical) (word : 13 ≤ bits) (hi : p.afterDirect ≤ s) :
    p.fromExtra s (2^(p.bits s)-1) ≤ 2^bits-4 ↔ s < p.endOf bits := by
  let q := bits-p.postBits-2
  have limit : 8 ≤ q := by unfold q;have := valid.1;omega
  have enough : 256 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) limit
  have small : p.scale ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) valid.1
  have pos : 0 < p.scale := Nat.two_pow_pos _
  have power : 2^bits = 4*2^q*p.scale := by
    change 2^bits = 2^2*2^q*2^p.postBits
    rw [← Nat.pow_add,← Nat.pow_add,show 2+q+p.postBits = bits by unfold q;have := valid.1;omega]
  have low : 4 ≤ 2^bits := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ bits by omega)
  have eq : p.row s*p.scale + (s-p.afterDirect)%p.scale = s-p.afterDirect := by
    rw [row,Nat.mul_comm,Nat.div_add_mod]
  have formula := end_identity hi
  have exact := crossing (y := p.row s) enough pos small valid.2
    (Nat.mod_lt (s-p.afterDirect) pos)
  rw [eq,← power] at exact
  change _ ↔ s < p.afterDirect + (edge q*p.scale + _)
  omega

theorem legal_cut (valid : p.Physical) (word : 13 ≤ bits) :
    p.legalAt bits s ↔ s < p.cutoff bits := by
  unfold cutoff legalAt
  cases large : p.large with
  | false => simp
  | true =>
    by_cases hi : p.afterDirect ≤ s
    · rw [allowed_band valid word hi]
      simp [Nat.not_lt_of_ge hi,Nat.lt_min]
    · simp [show s < p.afterDirect by omega,Nat.lt_min]
      simp only [endOf];omega

theorem allowed_cut (valid : p.Physical) :
    p.allowed s ↔ s < p.cutoff 63 := legal_cut valid (by decide)

theorem in_alphabet (p : Distances) (bits : Nat) :
    p.cutoff bits ≤ p.alphabet := by unfold cutoff;split <;> omega

end RCompress.Brotli.Distances
