import RCompress.Algorithms.Reservation.SafeInversion

namespace RCompress.LZ.Reservation

namespace Inverse

/-- Return the execution order directly on the certified branch.
    Outside it retain the checked guess and the exact fallback. -/
def generate (h p r d v : Nat) (pos : 0 < d) :=
  if Safe h p r d then some (forward h p d v)
  else (choose h p r d v pos).map List.reverse

theorem generateEq (h p r d v : Nat) (pos : 0 < d) :
    generate h p r d v pos = (oracle (ratio h p r d pos) v).map List.reverse := by
  rw [generate]
  split
  next fit => simp [(exact pos fit v).1,path]
  next => rw [choice]

theorem samePlan (h p r d v : Nat) (pos : 0 < d) :
    generate h p r d v pos = (Plan.solve (ratio h p r d pos) v).map List.reverse := by
  rw [generateEq,Plan.exactSolution]

theorem doubles (v : Nat) :
    generate 2 3 4 1 v (by decide) = some (forward 2 3 1 v) := by
  rw [generate,ite_eq_left (by decide : Safe 2 3 4 1)]

theorem doublesOptimal (v : Nat) :
    Best (fixed 2 3 4) v (path 2 3 1 v) :=
  correct.mp (exact (by decide : 0 < 1) (by decide : Safe 2 3 4 1) v).1

end Inverse

end RCompress.LZ.Reservation
