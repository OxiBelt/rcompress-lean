import Std

namespace RCompress.LZ.Rotate

/-- Labels below w name old history positions, oldest first.
    Larger labels name distinct positions in the external prefix. -/
def label (w d x : Nat) :=
  if x < w then x
  else
    let u := (x-w)%d
    if u < d-w then w+u else w-(d-u)

def physical (w c i : Nat) := if c+i < w then c+i else c+i-w

def logical (w c y : Nat) := if c ≤ y then y-c else w+y-c

variable {w d n c i x y : Nat}

theorem inverse (cur : c < w) (room : i < w) :
    physical w c i < w ∧ logical w c (physical w c i) = i := by
  unfold physical logical
  split <;> split <;> omega

theorem inverse' (cur : c < w) (room : y < w) :
    logical w c y < w ∧ physical w c (logical w c y) = y := by
  unfold logical physical
  split <;> split <;> omega

theorem shift (d a b k : Nat) :
    (a+k)%d = (b+k)%d ↔ a%d = b%d := by
  have add (x y z : Nat) (eq : x%d = y%d) : (x+z)%d = (y+z)%d := by
    rw [← Nat.mod_add_mod,eq,Nat.mod_add_mod]
  constructor
  · intro h
    by_cases zero : d = 0
    · simp [zero] at h ⊢;exact h
    have key : ∀ x, (x+k+(d-k%d))%d = x%d := by
      intro x
      rw [Nat.add_assoc,← Nat.add_mod_mod,← Nat.mod_add_mod k,
        Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt k (Nat.pos_of_ne_zero zero))),
        Nat.mod_self,Nat.add_zero]
    simpa only [key] using add _ _ (d-k%d) h
  · exact add _ _ _

theorem apart (lo : y ≤ x) (short : x < y+d) (eq : x%d = y%d) : x = y := by
  have same : (x-y)%d = 0%d :=
    (shift d (x-y) 0 y).mp (by rw [Nat.sub_add_cancel lo,Nat.zero_add];exact eq)
  rw [Nat.mod_eq_of_lt (by omega : x-y < d),Nat.zero_mod] at same
  omega

theorem congruent (pos : 0 < d) (room : y < w) :
    label w d x = y ↔
      x = y ∨ w-d ≤ y ∧ y ≤ x ∧ x%d = y%d := by
  rw [label]
  split
  next small =>
    constructor
    · intro h;exact .inl h
    · rintro (eq|⟨head,le,eq⟩)
      · exact eq
      · exact apart le (by omega) eq
  next late =>
    dsimp only
    have bound := Nat.mod_lt (x-w) pos
    constructor
    · intro eq
      split at eq
      next => omega
      next used =>
        refine .inr ⟨by omega,by omega,?_⟩
        have target : (x-w)%d+w = y+d := by omega
        rw [← Nat.add_mod_right y d,← target,Nat.mod_add_mod,
          Nat.sub_add_cancel (by omega : w ≤ x)]
    · rintro (eq|⟨le,_,same⟩)
      · omega
      · have offset : ((x-w)%d+w)%d = (y+d-w+w)%d := by
          rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega : w ≤ x),
            Nat.sub_add_cancel (by omega : w ≤ y+d),Nat.add_mod_right,same]
        have modEq := (shift ..).mp offset
        rw [Nat.mod_mod,Nat.mod_eq_of_lt (by omega : y+d-w < d)] at modEq
        split <;> omega

end RCompress.LZ.Rotate
