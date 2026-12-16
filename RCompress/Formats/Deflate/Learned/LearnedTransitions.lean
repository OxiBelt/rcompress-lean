import RCompress.Formats.Deflate.Learned.LearnedEnvelope

namespace RCompress.Deflate.Learned.Skyline
variable {u v w : Nat}

theorem mono (wide : 0 < u) (le : u ≤ v) (room : v ≤ 16385) :
    slots u ≤ slots v := by
  rw [← equality wide (Nat.le_trans le room),← equality (Nat.lt_of_lt_of_le wide le) room,
    choices,choices,List.length_append,List.length_append]
  exact Nat.add_le_add_right (raising le) _

theorem firstMaximum (wide : 0 < w) (sat : w ≤ 16385) :
    slots w = 27 ↔ 8194 ≤ w := by
  constructor
  · intro eq
    apply Nat.le_of_not_gt
    intro small
    have h := mono wide (show w ≤ 8193 by omega) (by decide)
    rw [eq,show slots 8193 = 26 by decide +kernel] at h
    omega
  · intro ge
    have h := mono (by decide) ge sat
    rw [show slots 8194 = 27 by decide +kernel] at h
    exact Nat.le_antisymm (Nat.min_le_left ..) h

theorem reachable (wide : 0 < w) (sat : w ≤ 16385) :
    (∃ b ds, Distinct b w ds ∧ ds.length = 27) ↔ 8194 ≤ w := by
  rw [← firstMaximum wide sat]
  constructor
  · rintro ⟨_,_,ok,eq⟩
    exact Nat.le_antisymm (Nat.min_le_left ..) (eq ▸ enough ok)
  · intro eq
    exact ⟨_,_,independent sat,(equality wide sat).trans eq⟩

end RCompress.Deflate.Learned.Skyline
