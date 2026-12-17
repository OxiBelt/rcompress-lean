import RCompress.Algorithms.Reservation.MaximalPolicy

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

def policy (s : Shape) (v : Nat) :=
  if v = 0 then [] else v :: chain s (edge s (depth s v-1))

theorem positiveDepth (s : Shape) {v : Nat} (live : 0 < v) : 0 < depth s v := by
  rw [depthStep s live]
  omega

variable {p : Budget} {s : Shape}

theorem certificate (ok : Applies p s) (v : Nat) :
    Robust p v (policy s v) (v-depth s v) := by
  rcases Nat.eq_zero_or_pos v with z|live
  · subst v
    rw [policy,ite_eq_left rfl,depthZero,Nat.sub_zero]
    exact ⟨start _,by intro n pos le;omega,fun _ _ _ _ => ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩⟩
  · have pos := positiveDepth s live
    have level : depth s v = depth s v-1+1 := by omega
    rw [policy,ite_eq_right (by omega)]
    have law := maximal ok level
    rw [← level] at law
    exact law

theorem optimal (ok : Applies p s) (v : Nat) :
    Regret.solve p v = some (policy s v) ∧
    loss p v (policy s v) = v-depth s v :=
  robust.mp (certificate ok v)

theorem policyDepth (s : Shape) (v : Nat) : (policy s v).length = depth s v := by
  rcases Nat.eq_zero_or_pos v with z|live
  · subst v;simp [policy,depthZero]
  · have pos := positiveDepth s live
    rw [policy,ite_eq_right (by omega),List.length_cons,← depth,depthAt]
    omega

end Levels

end Regret

end RCompress.LZ.Reservation
