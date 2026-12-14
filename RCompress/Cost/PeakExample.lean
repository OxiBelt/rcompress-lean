import RCompress.Core.PeakJump

namespace RCompress.SeriesCost

def splitExample : List (List Bill) :=
  [[⟨7,1⟩,⟨6,3⟩],[⟨7,1⟩,⟨6,4⟩]]

/-- Independent improvements at peaks 3 and 4. Testing only
    the initial peak and its round-up to four loses a point. -/
theorem distinct_steps :
    (points id splitExample).length = 3 ∧
    Bill.mk 13 3 ∈ points id splitExample ∧
    Bill.mk 13 3 ∉ pair id (fun w => (w+3)/4*4) splitExample := by
  decide +kernel

theorem not_synchronized (g : Nat → Nat) : ¬ Synchronized id g splitExample := by
  intro ok
  have a := ok.2 [⟨7,1⟩,⟨6,3⟩] (by decide) ⟨7,1⟩ (by decide) ⟨6,3⟩ (by decide) 1
    (by decide) (by decide) (by decide)
  have b := ok.2 [⟨7,1⟩,⟨6,4⟩] (by decide) ⟨7,1⟩ (by decide) ⟨6,4⟩ (by decide) 1
    (by decide) (by decide) (by decide)
  change 3 = g 1 at a
  change 4 = g 1 at b
  omega

end RCompress.SeriesCost
