import RCompress.Cost.ObligatoryRuns

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic Wire

variable {b : Books} {bits : Bits}

theorem obligations {m : Metadata} {xs : List Nat} (ok : m.valid .complete)
    (wire : Widths m.alphabet none xs bits) :
    strong xs ≤ m.bits.length+bits.length := by
  obtain ⟨rs,path,rfl⟩ := decode (correspond m) wire
  obtain ⟨q,hit,le⟩ := (optimal _ _).cover _ (charged path).1
  obtain ⟨live,limit⟩ := compose path
  have bill := rate_min live
  have len := metadata ok path
  rw [size_meta,(path.encode (correspond m)).2]
  simp only [strong,relaxed,hit,Option.map_some,Option.getD_some]
  omega

theorem complete (h : HeaderSpec .complete b bits) :
    proposed b ≤ bits.length := by
  refine Nat.max_le.mpr ⟨strengthened h,?_⟩
  cases h with
  | trees info _ _ wire _ =>
    obtain ⟨ok,rfl⟩ := meta_encoding.mp info
    rw [List.length_append];exact obligations ok wire

end RCompress.Deflate.Describe.Obligation
