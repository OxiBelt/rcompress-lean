import RCompress.Algorithms.Reservation.OnlineGrowth

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

/-- A repeated maximum at demands two and three violates strict
    growth. All these caps are monotone and both schedules succeed. -/
def flat : Budget where
  cap n := ⟨if n ≤ 1 then 2 else if n ≤ 3 then 3 else 6,20,60⟩
  monotone := by
    intro i j le
    simp only [Bill.within]
    split <;> split <;> repeat' first | omega | split

theorem noShape (s : Shape) : ¬Applies flat s := by
  intro ok
  have left := exactReach ok (show Best flat 1 [1] from correct.mp (by decide))
  have right := exactReach ok (show Best flat 2 [2] from correct.mp (by decide))
  have a : 3 = s.high 1 := left
  have b : 3 = s.high 2 := right
  have less := s.strict (by decide : 1 < 2)
  omega

theorem failsTie : greedy flat 5 = some [5,3,2] ∧
    loss flat 5 [5,3,2] = 2 ∧ Robust flat 5 [5,3,1] 2 := by
  rw [robust]
  decide +kernel

theorem losesBoth : greedy flat 6 = some [6,3,2] ∧
    loss flat 6 [6,3,2] = 3 ∧ Robust flat 6 [6,3,1] 2 ∧
    [6,3,1].sum < [6,3,2].sum := by
  rw [robust]
  decide +kernel

end Levels

end Regret

end RCompress.LZ.Reservation
