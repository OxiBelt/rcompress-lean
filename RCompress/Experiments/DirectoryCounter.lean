import RCompress.Cost.DirectoryThreshold
import RCompress.Experiments.FooterPairs

namespace RCompress.Container.Access.Examples

/-- Complete footer, followed by no data on the right and
    preceded by no resource on the left. -/
def noResource : Array UInt8 := #[145,10,66,82,4,3,10,0,0]

theorem insufficient (brief : Bool) :
    allow {} brief 0 noResource = true ∧ inspect {} noResource.toList = none := by
  cases brief <;> decide +kernel

theorem differing :
    allow {} true 0 Footer.Pairs.invalid.toArray = true ∧
    allow {} false 0 Footer.Pairs.invalid.toArray = false := by decide +kernel

theorem blocked (s : Brotli.Standard) (brief : Bool) :
    guarded {} s brief 0 noResource = none ∧
    guarded {} s brief 0 Footer.Pairs.invalid.toArray = none := by
  rw [identical,identical,extract]
  have no := (insufficient brief).2
  constructor
  · simp only [no];rfl
  · exact refusal (p := {}) s differing.2

end RCompress.Container.Access.Examples
