import RCompress.Cost.StartAlphabet
import RCompress.Cost.CompleteFloor

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic Wire

def estimate (xs : List Nat) :=
  let first := starts none xs
  14 + 3 * extent first + relaxed xs + minimum first - first.length

def score (b : Books) := max 83 (estimate (b.literals++b.distances))

variable {b : Books} {bits : Bits}

theorem data {m : Metadata} {xs : List Nat} (ok : m.valid .complete)
    (wire : Widths m.alphabet none xs bits) :
    estimate xs ≤ m.bits.length+bits.length := by
  obtain ⟨rs,path,rfl⟩ := decode (correspond m) wire
  have low := row path
  have bill := alphabet path
  have len := metadata ok path
  rw [size_meta,(path.encode (correspond m)).2]
  simp only [estimate]
  omega

theorem bound (h : HeaderSpec .complete b bits) : score b ≤ bits.length := by
  refine Nat.max_le.mpr ⟨h.complete_minimum.1,?_⟩
  cases h with
  | trees info _ _ wire _ =>
    obtain ⟨ok,rfl⟩ := meta_encoding.mp info
    rw [List.length_append]
    exact data ok wire

end RCompress.Deflate.Describe.Obligation
