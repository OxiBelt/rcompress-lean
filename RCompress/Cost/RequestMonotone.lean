import RCompress.Cost.HeaderOrder

namespace RCompress.Deflate.Race

variable {p : Price} {a b c d x y : Nat} {first : Bool}

theorem stronger (left : a ≤ c) (right : b ≤ d)
    (prior : Certifies p a b first x y) : Certifies p c d first x y := by
  cases first <;> simp only [Certifies,Bool.false_eq_true,↓reduceIte] at prior ⊢
  · exact fun n le => prior _ (Nat.le_trans right le)
  · exact fun n le => prior _ (Nat.le_trans left le)

theorem improves (p : Price) (left : a ≤ c) (right : b ≤ d)
    (valid : c ≤ x) (bound : d ≤ y) :
    budget p c d x y ≤ budget p a b x y := by
  have first := bounds p a b (start p a b) x y
  have second := bounds p c d (start p c d) x y
  by_cases once : budget p a b x y = 1
  · obtain ⟨order,h⟩ := (exact (Nat.le_trans left valid) (Nat.le_trans right bound) p).mp once
    rw [(exact valid bound p).mpr ⟨order,stronger left right h⟩,once];decide
  · unfold budget at *
    omega

end RCompress.Deflate.Race
