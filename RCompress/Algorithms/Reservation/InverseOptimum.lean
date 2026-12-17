import RCompress.Algorithms.Reservation.BackwardsPlan
import RCompress.Algorithms.Reservation.ExactPlanner

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p d r v : Nat}

theorem optimal (pos : 0 < d) (room : d ≤ factor h p d)
    (ok : Valid (ratio h p r d pos) v (path h p d v)) :
    Best (ratio h p r d pos) v (path h p d v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact origin _
    rw [splitPath pos room live] at ok ⊢
    have eq := (order pos room (parent h p d v)).last
    obtain ⟨valid,step⟩ := prior ok
    rw [eq] at valid step
    apply earliest (ih _ (contract pos room live).2 valid) step
    rintro i lt ⟨_,_,can⟩
    have lo := (inverse (Nat.lt_of_lt_of_le pos room)).mpr ((charges pos).mp can).2.1
    omega

theorem check (pos : 0 < d) (room : d ≤ factor h p d) :
    accepts (ratio h p r d pos) (path h p d v) ↔
      oracle (ratio h p r d pos) v = some (path h p d v) := by
  rw [acceptsIff,(order pos room v).last,correct]
  exact ⟨optimal pos room,fun h => h.1⟩

/-- If the cheap guess fails, the exact table can still succeed. -/
def choose (h p r d v : Nat) (pos : 0 < d) : Option (List Nat) :=
  let budget := ratio h p r d pos
  if d ≤ factor h p d then
    let xs := path h p d v
    if accepts budget xs then some xs else Plan.solve budget v
  else Plan.solve budget v

theorem choice (h p r d v : Nat) (pos : 0 < d) :
    choose h p r d v pos = oracle (ratio h p r d pos) v := by
  simp only [choose,Plan.exactSolution]
  split
  next room =>
    split
    next hit => exact ((check pos room).mp hit).symm
    next => rfl
  next => rfl

end Inverse

end RCompress.LZ.Reservation
