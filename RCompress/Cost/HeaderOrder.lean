import RCompress.Cost.HeaderQuery

namespace RCompress.Deflate.Race

def start (p : Price) (a b : Nat) := decide (wins p a b)

def budget (p : Price) (a b x y : Nat) := queries p a b (start p a b) x y

variable {p : Price} {a b x y : Nat} {first : Bool}

theorem unique (left : a ≤ x) (right : b ≤ y)
    (one : Certifies p a b first x y) : first = start p a b := by
  cases first with
  | true =>
    simp only [Certifies,↓reduceIte] at one
    exact (decide_eq_true (monotone (Nat.le_refl _) right ((output ..).mp (one a (Nat.le_refl _))))).symm
  | false =>
    simp only [Certifies,Bool.false_eq_true,↓reduceIte] at one
    apply Eq.symm
    apply decide_eq_false
    intro yes
    have bad := (one b (Nat.le_refl _)).symm.trans
      ((output ..).mpr (monotone left (Nat.le_refl _) yes))
    unfold ordinary at bad
    split at bad <;> contradiction

theorem best (left : a ≤ x) (right : b ≤ y) (p : Price) (first : Bool) :
    budget p a b x y ≤ queries p a b first x y := by
  by_cases just : queries p a b first x y = 1
  · rw [unique left right ((necessary ..).mp just)];exact Nat.le_refl _
  · have := bounds p a b first x y
    have := bounds p a b (start p a b) x y
    unfold budget;omega

theorem exact (left : a ≤ x) (right : b ≤ y) (p : Price) :
    budget p a b x y = 1 ↔ ∃ f, Certifies p a b f x y := by
  constructor
  · exact fun enough => ⟨_,(necessary ..).mp enough⟩
  · rintro ⟨f,cert⟩
    rw [unique left right cert] at cert
    exact (necessary ..).mpr cert

theorem both (left : a ≤ x) (right : b ≤ y) (p : Price) :
    budget p a b x y = 2 ↔ ∀ f, ¬ Certifies p a b f x y := by
  rw [← not_exists,← exact left right p]
  have := bounds p a b (start p a b) x y
  unfold budget;omega

theorem examples :
    budget ⟨10,10,10⟩ 83 83 83 87 = 1 ∧
    budget ⟨10,10,10⟩ 83 83 87 83 = 2 ∧
    budget ⟨40,40,3⟩ 83 83 105 84 = 1 ∧
    start ⟨40,40,3⟩ 83 83 = true := by decide +kernel

end RCompress.Deflate.Race
