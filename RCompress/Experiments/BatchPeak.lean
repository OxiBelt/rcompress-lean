import RCompress.Cost.BatchBounds

namespace RCompress.Deflate.Describe.Finite.Test
open RCompress.Deflate.Dynamic

def alternating (n w : Nat) := (List.replicate n [w,0]).flatten

def exampleBook : Books :=
  ⟨alternating 113 7 ++ alternating 30 8,alternating 16 4,by decide +kernel,by decide +kernel⟩

def exampleMeta : Metadata :=
  ⟨286,32,[0,1,0,3,3,3,0,0,0,0,0,3],by decide +kernel⟩

theorem available : CountsOK exampleBook ∧
    Legal .complete exampleBook.literals exampleBook.distances ∧ exampleMeta.valid .complete := by
  unfold CountsOK Legal Metadata.valid
  decide +kernel

set_option maxRecDepth 4096 in
theorem maximum :
    queries (prices exampleMeta) (exampleBook.literals++exampleBook.distances) = 1113 := by
  decide +kernel

theorem feasible : ∃ bs, HeaderSpec .complete exampleBook bs := by
  have direct : ∀ x ∈ exampleBook.literals++exampleBook.distances,
      x < 16 ∧ exampleMeta.alphabet.active x := by
    have h : ∀ x ∈ exampleBook.literals++exampleBook.distances,
        x < 16 ∧ 0 < prices exampleMeta x := by decide +kernel
    exact h
  exact ⟨_,.trees (meta_encoding.mpr ⟨available.2.2,rfl⟩)
    (by decide +kernel) (by decide +kernel) (direct_spec _ _ direct) available.2.1⟩

end RCompress.Deflate.Describe.Finite.Test
