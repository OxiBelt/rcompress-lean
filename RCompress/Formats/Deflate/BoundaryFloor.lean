import RCompress.Cost.BoundaryLedger

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic Wire

def corrected (xs : List Nat) :=
  let first := changes none xs
  14 + 3 * extent (starts none xs) + relaxed xs + minimum first - first.length

def refined (b : Books) := max (score b) (corrected (b.literals++b.distances))

variable {b : Books} {bits : Bits}

theorem all_changes {m : Metadata} {xs : List Nat} (ok : m.valid .complete)
    (wire : Widths m.alphabet none xs bits) :
    corrected xs ≤ m.bits.length+bits.length := by
  obtain ⟨rs,path,rfl⟩ := decode (correspond m) wire
  obtain ⟨q,hit,le⟩ := (optimal _ _).cover _ (charged path).1
  obtain ⟨live,limit⟩ := budget path
  have bill := rate_min live
  have len := metadata ok path
  rw [size_meta,(path.encode (correspond m)).2]
  simp only [corrected,relaxed,hit,Option.map_some,Option.getD_some]
  omega

theorem strengthened (h : HeaderSpec .complete b bits) :
    refined b ≤ bits.length := by
  refine Nat.max_le.mpr ⟨bound h,?_⟩
  cases h with
  | trees info _ _ wire _ =>
    obtain ⟨ok,rfl⟩ := meta_encoding.mp info
    rw [List.length_append];exact all_changes ok wire

end RCompress.Deflate.Describe.Obligation
