import RCompress.Cost.ForcedSlots

namespace RCompress.PrefixCode.Dual.Test

def frequency (m i : Nat) :=
  if i = 0 then 2*m else if i < 3 then m else 1

def trial (i : Nat) := if i = 0 then 1 else 2

theorem target {m : Nat} (pos : 0 < m) :
    ∀ i ∈ [0,1,2,3], Stable 2 (2*m) (frequency m i) (trial i) := by
  simp [Stable,frequency,trial,slots]
  omega

theorem forced {m : Nat} (pos : 0 < m) (ls : List Nat) (valid : Fits ls 2)
    (live : Required ls [0,1,2,3]) :
    8*m+2 ≤ weight (frequency m) (width ls) [0,1,2,3] := by
  have h := excess (target pos) (by decide) valid live (gap := 1) (by decide +kernel)
  simp [weight,trial,frequency] at h ⊢
  omega

theorem attained (m : Nat) :
    Fits [2,2,2,2] 2 ∧ Required [2,2,2,2] [0,1,2,3] ∧
    weight (frequency m) (width [2,2,2,2]) [0,1,2,3] = 8*m+2 := by
  refine ⟨by decide,by unfold Required;decide,?_⟩
  simp [weight,frequency,width];omega

end RCompress.PrefixCode.Dual.Test
