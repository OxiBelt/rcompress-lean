import RCompress.Cost.CycleCounts

namespace RCompress.LZ.Rotate

def forward (w d n : Nat) := min (min w n) (max (w-d) (n%d))
def backward (w d n : Nat) := min w (max w d - n%d)
def optimum (w d n : Nat) := if d = w then 0 else min (forward w d n) (backward w d n)

variable {w d n c : Nat}

theorem residual {x y : Nat} (eq : x%d = y%d) (lt : y < x) : y+d ≤ x :=
  Nat.le_of_not_gt (fun h => Nat.ne_of_gt lt (apart (Nat.le_of_lt lt) h eq))

theorem lastEnd (pos : 0 < d) (cur : c < w) (someLeft : last w d n c < c) :
    last w d n c = w-d ∧ c+d = w+n%d := by
  unfold last at *
  split at someLeft
  next ok =>
    rw [ite_eq_left ok]
    have bound := Nat.mod_lt n pos
    have same : (w+n%d)%d = c%d := by rw [Nat.add_mod_mod,Nat.add_comm,ok]
    have low := residual same (by omega)
    have eq := apart (d := d) (x := w+n%d) (y := c+d) low (by omega) (by rw [Nat.add_mod_right,same])
    omega
  next => omega

theorem firstStart (cur : c < w) (someRight : first w d n c < w) :
    c%d = n%d ∧ c ≤ first w d n c ∧ forward w d n ≤ first w d n c := by
  unfold first forward at *
  split at someRight
  next eq =>
    rw [ite_eq_left eq];subst c;omega
  next ne =>
    rw [ite_eq_right ne]
    split at someRight
    next ok =>
      rw [ite_eq_left ok]
      have := Nat.mod_le c d;omega
    next => omega

theorem both (pos : 0 < d) (cur : c < w) (diff : d ≠ w)
    (left : last w d n c < c) (right : first w d n c < w) :
    2*d ≤ w ∧ kept w d n c ≤ d := by
  obtain ⟨endAt,sum⟩ := lastEnd pos cur left
  obtain ⟨same,start,_⟩ := firstStart cur right
  have small := Nat.mod_le c d
  have before : n%d < c := by omega
  have first := residual (x := c) (y := n%d) (by rw [Nat.mod_mod,same]) before
  rw [formula pos cur,endAt];omega

theorem lower (pos : 0 < d) (cur : c < w) (n : Nat) : optimum w d n ≤ cost w d n c := by
  rw [optimum]
  split
  · exact Nat.zero_le _
  next diff =>
    by_cases left : last w d n c < c
    · by_cases right : first w d n c < w
      · obtain ⟨big,limit⟩ := both pos cur diff left right
        have := Nat.mod_lt n pos
        rw [cost,forward];omega
      · obtain ⟨stop,sum⟩ := lastEnd pos cur left
        rw [cost,formula pos cur,backward];omega
    · by_cases right : first w d n c < w
      · obtain ⟨_,_,small⟩ := firstStart cur right
        rw [cost,formula pos cur];omega
      · rw [cost,formula pos cur,forward];omega

end RCompress.LZ.Rotate
