import RCompress.Algorithms.Reservation.PlannerCosts
import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule

namespace RCompress.LZ.Reservation

namespace Plan

/-- Every feasible competitor is more expensive unless it is the
    returned history itself. No event-count tie breaker is used. -/
theorem comparison {p : Budget} {v : Nat} {ys : List Nat} (ok : Valid p v ys) :
    ∃ xs, solve p v = some xs ∧ (xs = ys ∨ xs.sum < ys.sum) := by
  obtain ⟨xs,hit,best⟩ := attained ⟨ys,ok⟩
  refine ⟨xs,(exactSolution _ _).trans hit,?_⟩
  rcases Nat.lt_or_ge xs.sum ys.sum with less|more
  · exact Or.inr less
  · have alt : Best p v ys := ⟨ok,fun zs valid => Nat.le_trans more (best.2 _ valid)⟩
    exact Or.inl (unique best alt)

theorem againstDoubling (v : Nat) :
    ∃ xs, solve (fixed 2 3 4) v = some xs ∧
      (xs = doubling v ∨ xs.sum < (doubling v).sum) :=
  comparison (twiceHeld v)

theorem againstUniform {h b r d : Nat} (pos : 0 < d) (ok : Joint.Feasible h b r d) (v : Nat) :
    ∃ xs, solve (ratio h b r d pos) v = some xs ∧
      (xs = Joint.schedule h b d v ∨ xs.sum < (Joint.schedule h b d v).sum) :=
  comparison (Joint.achievable pos ok v)

theorem finiteGap : solve (fixed 2 3 4) 32 = some [32,15,7,3,1] ∧
    (doubling 32).sum = 63 ∧ (Joint.schedule 2 3 1 32).sum = 84 := by
  decide

end Plan

end RCompress.LZ.Reservation
