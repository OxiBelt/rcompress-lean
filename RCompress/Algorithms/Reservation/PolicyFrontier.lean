import RCompress.Algorithms.Reservation.ConstrainedOptimum

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

/-- Ordinary Pareto efficiency over terminal writes and worst excess.
    Equal-cost alternatives are allowed by the definition. -/
def Efficient (p : Budget) (v : Nat) (xs : List Nat) :=
  Valid p v xs ∧ ∀ ys, Valid p v ys → ys.sum ≤ xs.sum → loss p v ys ≤ loss p v xs →
    ys.sum = xs.sum ∧ loss p v ys = loss p v xs

variable {p : Budget} {s : Shape} {xs ys : List Nat} {v g k : Nat}

theorem efficient (opt : Cheapest p v g xs) : Efficient p v xs := by
  refine ⟨opt.1,?_⟩
  intro zs valid lower gain
  have zfit := (lossIff valid).mp (Nat.le_trans gain ((lossIff opt.1).mpr opt.2.1))
  have other : Cheapest p v g zs := ⟨valid,zfit,
    fun _ ok cap => Nat.le_trans lower (opt.2.2 _ ok cap)⟩
  rw [unique other opt]
  exact ⟨rfl,rfl⟩

theorem own (eff : Efficient p v xs) : Cheapest p v (loss p v xs) xs := by
  refine ⟨eff.1,(lossIff eff.1).mp (Nat.le_refl _),?_⟩
  intro zs ok cap
  apply Nat.le_of_not_gt
  intro less
  have equal := (eff.2 _ ok (Nat.le_of_lt less) ((lossIff ok).mpr cap)).1
  omega

theorem member (ok : Applies p s) (live : k < depth s v) :
    Efficient p v (candidate s v k) := by
  have hi : depth s v ≤ v := (best ok _).1.1.height
  have eq : target v (v-(k+1)) = k := by unfold target;omega
  have chosen := cheaper (g := v-(k+1)) ok (by rwa [eq])
  rw [eq] at chosen
  exact efficient chosen

theorem representative (ok : Applies p s) (pos : 0 < v) (eff : Efficient p v xs) :
    ∃ k, k < depth s v ∧ xs = candidate s v k := by
  have small := lower ok eff.1
  have valid := (feasibleCut s pos).mpr small
  exact ⟨_,valid,unique (own eff) (cheaper ok valid)⟩

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
