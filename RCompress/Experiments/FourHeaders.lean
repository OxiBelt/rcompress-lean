import RCompress.Formats.Brotli.ResizeFront
import RCompress.Experiments.PairMeta

namespace RCompress.Brotli.Resize

def extremal : Profile := ⟨⟨24,false⟩,0,20⟩

theorem actual (t : ContextTables) (d : Sources) :
    Certified t d false (rawThenMetadata ⟨24,false⟩ [65] []) [65] extremal :=
  certificate t d (by unfold Window.Valid; decide) (by decide) (by decide) (by decide)

theorem sharp :
    (rawThenMetadata extremal.original [65] []).length = 5 ∧
    (best extremal false 5).length = 4 ∧
    (best extremal false 5).map (bill extremal 5) =
      [⟨40,0,16777200⟩,⟨48,4,1008⟩,⟨40,3,65520⟩,⟨40,1,262128⟩] := by
  decide +kernel

end RCompress.Brotli.Resize
