import RCompress.Algorithms.Reservation.ExactMaximum
import RCompress.Algorithms.Reservation.ExactExcess

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

def Cheapest (p : Budget) (v g : Nat) (xs : List Nat) :=
  Valid p v xs ∧ Within p v xs g ∧
    ∀ ys, Valid p v ys → Within p v ys g → xs.sum ≤ ys.sum

def target (v g : Nat) := v-(g+1)

variable {s : Shape} {p : Budget} {xs ys : List Nat} {g v k : Nat}

theorem feasibleCut (s : Shape) (live : 0 < v) :
    target v g < depth s v ↔ v-depth s v ≤ g := by
  have positive := positiveDepth s live
  unfold target
  omega

theorem precedes (ok : Applies p s) (valid : Valid p v (v::ys)) (bound : Within p v (v::ys) g) :
    pivot s v (target v g) ≤ top ys := by
  have low := required ok valid bound
  have cap := ok.bound (prior valid).2
  have pos := (limits s (top ys)).1
  apply earliest s ((s.adjoint _ _).mpr cap)
  unfold target
  omega

theorem cheaper (ok : Applies p s) (live : target v g < depth s v) :
    Cheapest p v g (candidate s v (target v g)) := by
  have valid := (legal ok live).1
  have gt := (qualified s v (target v g)).2
  have bill := score ok live
  refine ⟨valid,(lossIff valid).mp ?_,?_⟩
  · unfold target at *
    omega
  · intro zs allowed fit
    cases zs with
    | nil =>
      have z : 0 = v := allowed.1.last
      rw [← z,depthZero] at live
      omega
    | cons y ys =>
      have eq : y = v := allowed.1.last
      subst y
      have order := precedes ok allowed fit
      have cost := increasing (best ok _) (prior allowed).1 order
      rw [candidate,List.sum_cons,List.sum_cons]
      omega

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
