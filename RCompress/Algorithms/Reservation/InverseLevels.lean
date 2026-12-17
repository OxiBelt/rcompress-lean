import RCompress.Algorithms.Reservation.PhysicalReach
import RCompress.Algorithms.Reservation.ParentLevels
import RCompress.Algorithms.Reservation.SafeInversion

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

variable {h b d r : Nat}

theorem attachment (pos : 0 < d) (safe : Inverse.Safe h b r d) :
    Applies (ratio h b r d pos) (rational h b d pos (Nat.le_of_lt safe.1)) := by
  have room := Nat.le_of_lt safe.1
  let s := rational h b d pos room
  constructor
  · intro x y paid allowed
    exact (equals pos room).mpr ((Inverse.charges pos).mp allowed).2.1
  · intro x xs bestX
    have eq : xs = Inverse.path h b d x :=
      Reservation.unique bestX (correct.mp (Inverse.exact pos safe x).1)
    have posY : 0 < s.high x := Nat.lt_of_le_of_lt (Nat.zero_le _) (s.grows _)
    have edge : Inverse.parent h b d (s.high x) = x := upperParent s x
    have valid := Inverse.always pos safe (s.high x)
    rw [Inverse.splitPath pos room posY,edge] at valid
    have can := (prior valid).2
    rw [(Inverse.order pos room x).last,← eq] at can
    exact can

theorem chainEq (pos : 0 < d) (room : d ≤ Inverse.factor h b d) (v : Nat) :
    chain (rational h b d pos room) v = Inverse.path h b d v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rw [chainZero,Inverse.beginPath]
    · rw [chainStep _ live,Inverse.splitPath pos room live,
        ih _ (smaller _ live)]
      rfl

end Levels

end Regret

end RCompress.LZ.Reservation
