import RCompress.Cost.CycleLower

namespace RCompress.LZ.Rotate

def front (w d n : Nat) := if n ≤ w-d then n else if n%d < w then n%d else 0
def back (w d n : Nat) := w - (d - n%d)
def select (w d n : Nat) :=
  if d = w then n%d
  else if forward w d n ≤ backward w d n then front w d n else back w d n

variable {w d n : Nat}

theorem firstCost (room : 0 < w) (pos : 0 < d) (n : Nat) :
    front w d n < w ∧ first w d n (front w d n) ≤ forward w d n := by
  have low := Nat.mod_le n d
  unfold front first forward
  by_cases limited : n ≤ w-d
  · rw [ite_eq_left limited];split <;> omega
  · rw [ite_eq_right limited]
    have eq : (n%d)%d = n%d := Nat.mod_mod ..
    split <;> split <;> first | omega | split <;> omega

theorem lastCost (room : 0 < w) (pos : 0 < d) (n : Nat) :
    back w d n < w ∧ w-(back w d n-last w d n (back w d n)) ≤ backward w d n := by
  have low := Nat.mod_lt n pos
  unfold back backward last
  split
  · omega
  next no =>
    by_cases eq : d-n%d ≤ w
    · have h : w-(d-n%d)+d = n%d+w := by omega
      have same := congrArg (· % d) h
      rw [Nat.add_mod_right,Nat.mod_add_mod] at same;contradiction
    · omega

theorem rotateOnly (w n : Nat) (room : 0 < w) :
    cost w w n (n%w) = 0 := by
  have lt := Nat.mod_lt n room
  have lo := Nat.mod_le n w
  rw [cost,formula room lt,first,last,Nat.mod_mod,Nat.add_mod_right,ite_eq_left rfl]
  split <;> first | omega | split <;> omega

theorem selected (room : 0 < w) (pos : 0 < d) (n : Nat) :
    select w d n < w ∧ cost w d n (select w d n) = optimum w d n := by
  rw [select]
  split
  next same => subst d;exact ⟨Nat.mod_lt _ room,by rw [rotateOnly w n room,optimum,ite_eq_left rfl]⟩
  next diff =>
    split
    next cheap =>
      obtain ⟨small,bound⟩ := firstCost room pos n
      refine ⟨small,Nat.le_antisymm ?_ (lower pos small _)⟩
      rw [optimum,ite_eq_right diff,cost,formula pos small];omega
    next cheap =>
      obtain ⟨small,bound⟩ := lastCost room pos n
      refine ⟨small,Nat.le_antisymm ?_ (lower pos small _)⟩
      rw [optimum,ite_eq_right diff,cost,formula pos small];omega

theorem minimum (room : 0 < w) (pos : 0 < d) (n : Nat) :
    ∀ c < w, cost w d n (select w d n) ≤ cost w d n c := by
  intro c cur
  rw [(selected room pos n).2];exact lower pos cur _

end RCompress.LZ.Rotate
