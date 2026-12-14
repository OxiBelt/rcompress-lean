import RCompress.Prefix.ProfileReach

namespace RCompress.PrefixCode.Threshold.Slice

def Ready (B j b x : Nat) := b ≤ B ∧ x ≤ b ∧ Reach j (B-b) x

def lo (B j x : Nat) := max x (B-peak j)
def hi (B j x : Nat) := B-least j x
def span (B j x : Nat) := hi B j x + 1 - lo B j x

variable {B j b x y : Nat}

theorem interval (pos : 0 < x) :
    Ready B j b x ↔ x ≤ 2^(j+1) ∧ lo B j x ≤ b ∧ b ≤ hi B j x := by
  rw [Ready,characterize,lo,hi]
  omega

theorem down (ok : Reach j b x) (le : y ≤ x) : Reach j b y := by
  obtain ⟨pow,min,max⟩ := bounds ok
  exact characterize.mpr ⟨by omega,Nat.le_trans (lower j le) min,max⟩

theorem descend (ok : Ready B j b x) : Reach (j+1) (B-(b-x)) (2*x) := by
  obtain ⟨cap,room,yes⟩ := ok
  rw [show B-(b-x) = B-b+x by omega]
  exact .step yes (Nat.le_refl _)

theorem index (pos : 0 < x) (ok : Ready B j b x) :
    b - lo B j x < span B j x := by
  obtain ⟨_,l,h⟩ := (interval pos).mp ok
  unfold span
  omega

theorem all {i : Nat} (pos : 0 < x) (cap : x ≤ 2^(j+1)) (live : i < span B j x) :
    Ready B j (lo B j x + i) x := by
  rw [interval pos]
  unfold span at live
  exact ⟨cap,by omega,by omega⟩

end RCompress.PrefixCode.Threshold.Slice
