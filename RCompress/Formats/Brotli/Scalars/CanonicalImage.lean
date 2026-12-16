import RCompress.Formats.Brotli.Scalars.LargestModulus

namespace RCompress.Brotli.Scalars

theorem whole (every : Bool) (xs : Bytes) (a b : Nat) :
    applyShift every a xs = applyShift every b xs ↔ a%period every xs = b%period every xs := by
  constructor
  · intro eq
    have h := congrArg (phase every) eq
    rw [(law ..).2,(law ..).2] at h
    exact (cancel (digitRange (pivot every xs)) ..).mp h
  · intro eq
    have each : ∀ p ∈ focus every (groups xs), move a p = move b p := by
      intro p hit
      have d : modulus p ∣ period every xs := dividesLargest hit
      rw [collision,← Nat.mod_mod_of_dvd a d,eq,Nat.mod_mod_of_dvd]
      exact d
    rw [act_eq]
    cases every with
    | true =>
      rw [mapAll,mapAll]
      exact List.map_congr_left each
    | false =>
      cases e : groups xs with
      | nil => rfl
      | cons p ps =>
        rw [act,act,each p (by rw [e];exact List.mem_cons_self)];rfl

theorem fullTurn (every : Bool) (xs : Bytes) :
    applyShift every (period every xs) xs = xs := by
  have h := (whole every xs (period every xs) 0).mpr (by simp)
  exact h.trans (identity ..)

/-- Normalize by sending the first widest active scalar to zero,
    using an internal displacement outside the wire domain if needed. -/
def normal (every : Bool) (xs : Bytes) :=
  applyShift every (period every xs-phase every xs) xs

theorem phaseBound (every : Bool) (xs : Bytes) : phase every xs < period every xs :=
  digitRange (pivot every xs)

theorem zero (every : Bool) (xs : Bytes) :
    phase every (normal every xs) = 0 ∧ period every (normal every xs) = period every xs := by
  have := phaseBound every xs
  rw [normal,(law ..).1,(law ..).2,Nat.add_sub_of_le (by omega),Nat.mod_self]
  exact ⟨rfl,rfl⟩

theorem denormalize (every : Bool) (xs : Bytes) :
    applyShift every (phase every xs) (normal every xs) = xs := by
  rw [normal,compose,Nat.sub_add_cancel (Nat.le_of_lt (phaseBound ..)),fullTurn]

theorem recoverWord (every : Bool) (xs ys : Bytes) :
    normal every xs = normal every ys ∧ phase every xs = phase every ys ↔ xs = ys := by
  constructor
  · rintro ⟨eq,h⟩
    have a := denormalize every xs
    rw [h,eq,denormalize] at a
    exact a.symm
  · rintro rfl; exact ⟨rfl,rfl⟩

end RCompress.Brotli.Scalars
