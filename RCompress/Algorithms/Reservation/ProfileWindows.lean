import RCompress.Algorithms.Reservation.ExactPolicySweep

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

def fits (s : Shape) (v price g : Nat) :=
  (points s v).any (fun q => q.writes ≤ price && q.excess ≤ g)

theorem fitsIff {p : Budget} {s : Shape} (ok : Applies p s) (v price g : Nat) :
    fits s v price g ↔ ∃ xs, Valid p v xs ∧ xs.sum ≤ price ∧ Within p v xs g := by
  simp only [fits,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨q,mem,limit,gap⟩
    obtain ⟨eff,cost,worst⟩ := read ok mem
    exact ⟨_,eff.1,by omega,(lossIff eff.1).mp (by omega)⟩
  · rintro ⟨xs,valid,limit,gap⟩
    obtain ⟨q,mem,price,better⟩ := covered ok valid
    exact ⟨q,mem,Nat.le_trans price limit,Nat.le_trans better ((lossIff valid).mpr gap)⟩

theorem twoWay {p : Budget} {s : Shape} (ok : Applies p s) {v price g : Nat} :
    fits s v price g ↔
      (∃ xs, solveLimit s v g = some xs ∧ xs.sum ≤ price) ∧
      ∃ ys, pick s v price = some ys ∧ Within p v ys g := by
  rw [fitsIff ok]
  constructor
  · rintro ⟨zs,valid,limit,allowed⟩
    have existsCheapest : ∃ xs, Cheapest p v g xs := by
      rcases Nat.eq_zero_or_pos v with z|live
      · subst v;exact ⟨_,zero p g⟩
      · have low := necessary ok valid allowed
        exact ⟨_,cheaper ok ((feasibleCut s live).mpr (by omega))⟩
    obtain ⟨xs,best⟩ := existsCheapest
    obtain ⟨ys,chosen,under,_⟩ := picked ok ⟨zs,valid,limit⟩
    have good := (under.2.2 zs valid limit).1
    exact ⟨⟨xs,(correctLimit ok).mpr best,Nat.le_trans (best.2.2 _ valid allowed) limit⟩,
      ⟨ys,chosen,(lossIff under.1).mp (Nat.le_trans good ((lossIff valid).mpr allowed))⟩⟩
  · rintro ⟨⟨xs,found,low⟩,_⟩
    have best := (correctLimit ok).mp found
    exact ⟨xs,best.1,low,best.2.1⟩

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
