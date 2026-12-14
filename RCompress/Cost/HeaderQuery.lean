import RCompress.Algorithms.HeaderRace

namespace RCompress.Deflate.Race

/-- After one query the chosen header must be the observed one, for every
    allowed value of the other header. False queries normal first. -/
def Certifies (p : Price) (a b : Nat) (first : Bool) (x y : Nat) : Prop :=
  if first then ∀ u, a ≤ u → select p u y = .merged
  else ∀ v, b ≤ v → select p x v = ordinary p x

def queries (p : Price) (a b : Nat) (first : Bool) (x y : Nat) :=
  (order p a b first x y).2

theorem bounds (p : Price) (a b : Nat) (first : Bool) (x y : Nat) :
    1 ≤ queries p a b first x y ∧ queries p a b first x y ≤ 2 := by
  unfold queries order
  split <;> split <;> simp

theorem necessary (p : Price) (a b : Nat) (first : Bool) (x y : Nat) :
    queries p a b first x y = 1 ↔ Certifies p a b first x y := by
  cases first with
  | true =>
    simp only [queries,order,Certifies,↓reduceIte]
    split
    next win =>
      exact iff_of_true rfl (fun _ le => (output ..).mpr (monotone le (Nat.le_refl _) win))
    next no =>
      exact iff_of_false (by simp) (fun all => no ((output ..).mp (all a (Nat.le_refl _))))
  | false =>
    simp only [queries,order,Certifies,Bool.false_eq_true,↓reduceIte]
    split
    next win =>
      apply iff_of_false (by simp)
      intro fixed
      have eq := (fixed _ (Nat.le_refl _)).symm.trans ((output ..).mpr win)
      unfold ordinary at eq
      split at eq <;> contradiction
    next none =>
      refine iff_of_true rfl ?_
      intro v le
      rw [select,ite_eq_right (fun hit => none (monotone (Nat.le_refl _) le hit))]

theorem disjoint {p : Price} {a b x y : Nat} (left : a ≤ x) (right : b ≤ y) :
    ¬ (Certifies p a b false x y ∧ Certifies p a b true x y) := by
  simp only [Certifies,Bool.false_eq_true,↓reduceIte]
  rintro ⟨one,two⟩
  have bad := (one y right).symm.trans (two x left)
  unfold ordinary at bad
  split at bad <;> contradiction

end RCompress.Deflate.Race
