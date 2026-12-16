import RCompress.Formats.Brotli.Scalars.CanonicalImage

namespace RCompress.Brotli.Scalars

theorem invariant (every : Bool) (n : Nat) (xs : Bytes) :
    normal every (applyShift every n xs) = normal every xs := by
  have x := phaseBound every xs
  have y := phaseBound every (applyShift every n xs)
  rw [(law ..).1] at y
  rw [normal,compose,(law ..).1,normal,whole]
  apply (cancel x _ _).mp
  rw [← Nat.add_assoc,← Nat.mod_add_mod,← (law every n xs).2,
    Nat.add_sub_of_le (Nat.le_of_lt y),Nat.add_sub_of_le (Nat.le_of_lt x)]

theorem period_eq {every : Bool} {xs ys : Bytes}
    (key : normal every xs = normal every ys) : period every xs = period every ys := by
  rw [← (zero every xs).2,key,(zero every ys).2]

def difference (every : Bool) (xs ys : Bytes) :=
  (phase every ys+period every xs-phase every xs)%period every xs

theorem subtract {x y m : Nat} (hx : x < m) (hy : y < m) (n : Nat) :
    (x+n)%m = y ↔ n%m = (y+m-x)%m := by
  rw [← cancel hx n (y+m-x),Nat.add_sub_of_le (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hy]

theorem signature (every : Bool) (n : Nat) (xs ys : Bytes) :
    applyShift every n xs = ys ↔ normal every xs = normal every ys ∧
      n%period every xs = difference every xs ys := by
  rw [← recoverWord every,invariant,(law ..).2]
  refine and_congr_right (fun key => ?_)
  have hi := phaseBound every ys
  rw [← period_eq key] at hi
  exact subtract (phaseBound every xs) hi n

theorem candidate (every : Bool) (xs ys : Bytes) :
    (∃ n, applyShift every n xs = ys) ↔ normal every xs = normal every ys := by
  constructor
  · rintro ⟨n,rfl⟩
    exact (invariant ..).symm
  · intro eq
    refine ⟨difference every xs ys,(signature ..).mpr ⟨eq,?_⟩⟩
    rw [difference,Nat.mod_mod]

theorem wireMatch (every : Bool) (p : Parameter) (xs ys : Bytes) :
    applyUnits (.shift p.val) every xs = ys ↔ normal every xs = normal every ys ∧
      displacement p%period every xs = difference every xs ys := by
  rw [refines,signature]

end RCompress.Brotli.Scalars
