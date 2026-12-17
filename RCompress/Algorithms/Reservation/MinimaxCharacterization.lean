import RCompress.Algorithms.Reservation.MinimaxAgreement

namespace RCompress.LZ.Reservation

namespace Regret

/-- Existence-independent certificate. The comparison quantifies over
    arbitrary histories with a declared upper bound on actual excess. -/
def Robust (p : Budget) (v : Nat) (xs : List Nat) (g : Nat) :=
  Valid p v xs ∧ Within p v xs g ∧
    ∀ ys k, Valid p v ys → Within p v ys k →
      g ≤ k ∧ (k ≤ g → xs.sum ≤ ys.sum)

variable {p : Budget} {v g : Nat} {xs : List Nat}

theorem robust : Robust p v xs g ↔ solve p v = some xs ∧ loss p v xs = g := by
  rw [winner]
  constructor
  · rintro ⟨ok,allowed,best⟩
    have low := (lossIff ok).mpr allowed
    have high := (best xs _ ok ((lossIff ok).mp (Nat.le_refl _))).1
    have eq := Nat.le_antisymm low high
    refine ⟨⟨ok,?_⟩,eq⟩
    intro ys valid
    rw [eq]
    exact best ys _ valid ((lossIff valid).mp (Nat.le_refl _))
  · rintro ⟨⟨ok,win⟩,rfl⟩
    refine ⟨ok,(lossIff ok).mp (Nat.le_refl _),?_⟩
    intro ys k valid allowed
    have low := (lossIff valid).mpr allowed
    have other := win _ valid
    exact ⟨Nat.le_trans other.1 low,fun cmp => other.2 (Nat.le_trans low cmp)⟩

theorem uniqueBoth {ys : List Nat} {k : Nat}
    (a : Robust p v xs g) (b : Robust p v ys k) : xs = ys ∧ g = k := by
  have ⟨sa,la⟩ := robust.mp a
  have ⟨sb,lb⟩ := robust.mp b
  cases Option.some.inj (sa.symm.trans sb)
  exact ⟨rfl,la.symm.trans lb⟩

theorem attainable (yes : ∃ xs, Valid p v xs) :
    ∃ xs g, Robust p v xs g ∧ g ≤ v-1 := by
  obtain ⟨xs,_,best⟩ := attained yes
  obtain ⟨ys,ok,_⟩ := result yes
  have cert := robust.mpr ⟨ok,rfl⟩
  exact ⟨_,_,cert,(cert.2.2 _ _ best.1 (atMost best)).1⟩

end Regret

end RCompress.LZ.Reservation
