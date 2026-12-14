import RCompress.Cost.HintThreshold
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Access

theorem positive_gap : ∃ a, quick {} true 0 a = true ∧ allow {} true 0 a = false :=
  ⟨(Examples.copiedWrong 4).toArray,by decide +kernel⟩

end RCompress.Container.Access
