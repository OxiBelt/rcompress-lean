import RCompress.Algorithms.Reservation.ForwardCursor
import RCompress.Algorithms.Reservation.CarryIndex

namespace RCompress.LZ.Reservation

namespace Plan

def restart (p : Budget) (s : State) := seek p s.rows 0 0 s.rows.size

theorem same {p : Budget} {s : State} (ok : Good p s) :
    (restart p s).index = (scan p s).index ∧
    ((scan p s).index < s.rows.size → (restart p s).cost = (scan p s).cost) ∧
    (restart p s).probes+s.probes = (scan p s).probes+s.cursor := by
  have old : Search p s.rows 0 0 (restart p s) :=
    search ok.valid (Nat.zero_add _)
  have fast := inspected ok
  have eq : (restart p s).index = (scan p s).index := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro lt
      exact old.skipped _ (Nat.zero_le _) lt (fast.hit (Nat.lt_of_lt_of_le lt old.bound)).1
    · apply Nat.le_of_not_gt
      intro lt
      exact (ok.discarded.trans fast.skipped) _ (Nat.zero_le _) lt
        (old.hit (Nat.lt_of_lt_of_le lt fast.bound)).1
  refine ⟨eq,?_,?_⟩
  · intro hit
    rw [(old.hit (by omega)).2,(fast.hit hit).2,eq]
  · rw [old.charge,fast.charge,eq]
    have := fast.first
    omega

theorem restartCost {p : Budget} {s : State} (ok : Good p s) :
    (restart p s).probes = (scan p s).index +
      if (scan p s).index < s.rows.size then 1 else 0 := by
  have old : Search p s.rows 0 0 (restart p s) :=
    search ok.valid (Nat.zero_add _)
  rw [old.charge,(same ok).1,Nat.zero_add,Nat.sub_zero]

end Plan

end RCompress.LZ.Reservation
