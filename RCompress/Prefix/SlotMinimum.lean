import RCompress.Prefix.SlotSlope

namespace RCompress.PrefixCode.Dual

variable {b price f d x y : Nat}

theorem walk (g : Nat → Nat) (x y : Nat) (le : x ≤ y)
    (forward : ∀ j, x ≤ j → j < y → g j ≤ g (j+1)) : g x ≤ g y := by
  induction y with
  | zero => rw [show x = 0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases last : x = y+1
    · rw [last];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (fun j low high => forward j low (by omega)))
      (forward _ (by omega) (by omega))

theorem minimum (ok : Stable b price f d) (pos : 0 < x) (hi : x ≤ b) :
    tax b price f d ≤ tax b price f x := by
  rcases Nat.le_total d x with left|right
  · exact walk _ _ _ left (fun _ low high => longer ok low (by omega))
  · let g := fun i => tax b price f (d-i)
    have h := walk g 0 (d-x) (Nat.zero_le _) (by
      intro j _ le
      rw [show g j = tax b price f (d-(j+1)+1) by unfold g;congr 1;omega]
      exact shorter ok (by omega) (by omega))
    simpa only [g,Nat.sub_zero,Nat.sub_sub_self right] using h

theorem priced (pos : 0 < d) (cap : d ≤ b) (k : Nat) :
    Stable b (2*k) (k*slots b d) d := by
  refine ⟨pos,cap,?_,?_⟩
  · by_cases top : d = b
    · exact Or.inl top
    · right
      rw [twice (by omega : d < b),Nat.mul_assoc,Nat.mul_comm 2]
      rw [Nat.mul_assoc];exact Nat.le_refl _
  · right
    rw [Nat.mul_assoc];omega

theorem rare (pos : 0 < b) (cheap : f ≤ price) : Stable b price f b := by
  exact ⟨pos,Nat.le_refl _,.inl rfl,.inr (by simpa [slots] using cheap)⟩

end RCompress.PrefixCode.Dual
