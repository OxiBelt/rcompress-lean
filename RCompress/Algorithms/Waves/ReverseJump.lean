import RCompress.Algorithms.Waves.ResidueShift
import RCompress.Algorithms.Waves.PeriodJump

namespace RCompress.LZ.Wave.Direct.Back

/-- d is the first-period capacity and k is the steady capacity.
    They can differ even at a fixed format distance. -/
def pull (d k n : Nat) (z : Back) :=
  let left := n-min k z.room
  if left = 0 then Back.mk z.price (min d z.room-n)
  else ⟨z.price+(left-1)/k+1,d-residual k left⟩

variable {d k n w : Nat} {z : Back} {a : Carry}

theorem good_pull (ok : Good w z) (fit : d ≤ w) :
    Good w (pull d k n z) := by
  have r : 0 < residual k (n-min k z.room) := Nat.succ_pos _
  have h := ok.1
  have back := ok.2
  simp only [pull,Good]
  split
  · dsimp only;omega
  · exact ⟨by dsimp only;omega,fun bad => (Nat.succ_ne_zero _ bad).elim⟩

def send (d k n : Nat) (a : Carry) :=
  let f := d-a.used
  if n ≤ f then Carry.mk a.issued (a.used+n)
  else charge a k (n-f-1)

theorem short_pull (ok : Good w z) (live : 0 < a.used) (pos : 0 < k)
    (length : 0 < n) (short : n ≤ min k z.room) :
    (pull d k n z).value a = z.value (send d k n a) := by
  have free : n-min k z.room = 0 := by omega
  rw [pull,ite_eq_left free,send]
  split
  next yes =>
    simp only [value]
    split <;> split <;> omega
  next no =>
    have rest : 0 < n-(d-a.used) := by omega
    rw [shift_value ok _ pos rest,rounds,ite_eq_left (by omega)]
    simp only [value]
    split <;> omega

end RCompress.LZ.Wave.Direct.Back

namespace RCompress.LZ.Wave.Direct.Back

variable {d k n w : Nat} {z : Back} {a : Carry}

theorem long_send (ok : Good w z) (live : 0 < a.used) (pos : 0 < k)
    (h : d ≤ k) (long : min k z.room < n) :
    z.value (send d k n a) =
      a.issued+z.price+rounds k (n-min k z.room-(d-a.used)) := by
  rw [send]
  split
  next yes =>
    have no : ¬a.used+n ≤ z.room := by omega
    rw [value,rounds,ite_eq_left (by omega : n-min k z.room-(d-a.used) = 0)]
    simp only [ite_eq_right no,Nat.add_zero]
  next no =>
    rw [shift_value ok _ pos (by omega : 0 < n-(d-a.used)),
      show n-(d-a.used)-min k z.room = n-min k z.room-(d-a.used) by omega]

theorem long_pull (ok : Good w z) (live : 0 < a.used) (pos : 0 < k)
    (h : d ≤ k) (long : min k z.room < n) :
    (pull d k n z).value a = z.value (send d k n a) := by
  have len : 0 < n-min k z.room := by omega
  have r : 0 < residual k (n-min k z.room) := Nat.succ_pos _
  rw [long_send ok live pos h long,shift pos len (by omega : d-a.used ≤ k),
    pull,ite_eq_right (Nat.ne_of_gt len)]
  simp only [value,Nat.add_sub_cancel]
  split <;> split <;> omega

def jump (d k n : Nat) (z : Back) := if n = 0 then z else pull d k n z

theorem jump_value (ok : Good w z) (live : 0 < a.used) (pos : 0 < k)
    (h : d ≤ k) (n : Nat) :
    (jump d k n z).value a = z.value (send d k n a) := by
  by_cases empty : n = 0
  · subst n
    simp [jump,send]
  rw [jump,ite_eq_right empty]
  by_cases short : n ≤ min k z.room
  · exact short_pull ok live pos (by omega) short
  · exact long_pull ok live pos h (Nat.lt_of_not_ge short)

theorem good_jump (ok : Good w z) (fit : d ≤ w) (k n : Nat) :
    Good w (jump d k n z) := by
  rw [jump];split
  · exact ok
  · exact good_pull ok fit

end RCompress.LZ.Wave.Direct.Back

namespace RCompress.LZ.Wave.Direct.Back

def copy (w cap d n : Nat) (z : Back) :=
  jump (min w d) (Period.steady w cap d) n z

theorem copy_good {w : Nat} {z : Back} (ok : Good w z) (cap d n : Nat) :
    Good w (copy w cap d n z) := good_jump ok (Nat.min_le_left ..) _ _

theorem copy_value {w d : Nat} {z : Back} {a : Carry}
    (ok : Good w z) (live : 0 < a.used) (pos : 0 < d) (cap n : Nat) :
    (copy w cap d n z).value a = z.value (Period.transfer w cap d n a) := by
  have wide := Nat.lt_of_le_of_lt (Nat.zero_le _) ok.1
  have le : min w d ≤ Period.steady w cap d := by
    unfold Period.steady Shortcut.ceiling;omega
  exact jump_value ok live (Period.positive wide pos cap) le n

end RCompress.LZ.Wave.Direct.Back
