import RCompress.Cost.LineMinimum

namespace RCompress.Deflate.Describe.Line.Test

/-- With no slack the partial repeat would overrun. One extra
    position makes that same rounded-up count feasible. -/
theorem tight :
    formula ⟨2,2,6,6,3⟩ = ⟨2,0⟩ ∧
    formula ⟨2,3,6,6,3⟩ = ⟨0,1⟩ ∧
    formula ⟨7,7,6,1,7⟩ = ⟨7,0⟩ ∧
    formula ⟨7,7,6,1,3⟩ = ⟨1,1⟩ := by decide +kernel

theorem unavailable :
    ¬Fits ⟨2,2,6,0,3⟩ (formula ⟨2,2,6,0,3⟩) ∧
    Fits ⟨2,3,6,0,3⟩ (formula ⟨2,3,6,0,3⟩) := by decide +kernel

end RCompress.Deflate.Describe.Line.Test
