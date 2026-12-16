import RCompress.Formats.Brotli.Scalars.InverseCriterion

namespace RCompress.Brotli.Scalars

def perform (every : Bool) : List Parameter → Bytes → Bytes
  | [],xs => xs
  | p::ps,xs => perform every ps (wire every p xs)

def undo (every : Bool) (p : Parameter) (xs : Bytes) : List Parameter :=
  if displacement p % period every xs = 0 then []
  else if period every xs = 2097152 ∧ p.val = 32768 then [32767,1]
  else [negate p]

theorem unaltered (every : Bool) (p : Parameter) (xs : Bytes) :
    wire every p xs = xs ↔ displacement p % period every xs = 0 := by
  rw [wire,refines]
  have h := whole every xs (displacement p) 0
  rw [identity,Nat.zero_mod] at h
  exact h

theorem corrected (every : Bool) (xs : Bytes) :
    wire every 1 (wire every 32767 (wire every 32768 xs)) = xs := by
  simp only [wire,refines,compose]
  have eq : displacement 32768+displacement 32767+displacement 1 = 2097152 := by decide
  have yes := whole every xs 2097152 0
  rw [identity,Nat.zero_mod,Nat.mod_eq_zero_of_dvd (show period every xs ∣ 2097152 from divides _)] at yes
  rw [eq];exact yes.mpr rfl

theorem roundtrip (every : Bool) (p : Parameter) (xs : Bytes) :
    perform every (undo every p xs) (wire every p xs) = xs := by
  unfold undo
  split
  next inactive => exact (unaltered ..).mpr inactive
  split
  next why =>
    have eq : p = 32768 := Fin.ext why.2
    subst p
    exact corrected every xs
  next single => exact (inverse ..).mpr (by omega)

theorem shortest (every : Bool) (p : Parameter) (xs : Bytes) :
    (undo every p xs).length ≤ 2 ∧ ∀ qs, perform every qs (wire every p xs) = xs →
      (undo every p xs).length ≤ qs.length := by
  constructor
  · unfold undo;split <;> first | decide | (split <;> simp)
  intro qs ok
  match qs with
  | [] =>
    have no := (unaltered every p xs).mp ok
    rw [undo,ite_eq_left no]
    exact Nat.le_refl _
  | [a] =>
    have ex := (existence every p xs).mp ⟨a,ok⟩
    rw [undo,ite_eq_right (show ¬ (period every xs = 2097152 ∧ p.val = 32768) by omega)]
    split <;> simp
  | _::_::_ =>
    unfold undo
    split
    · exact Nat.zero_le _
    split <;> simp

end RCompress.Brotli.Scalars
