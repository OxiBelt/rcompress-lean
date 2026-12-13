import RCompress.Cost.LiveSpace
import RCompress.Formats.Zstd.FSE.LiveRead

namespace RCompress.Zstd.FSE.Compact

/-- Logical scalar slots charged once for fixed structures, together
    with the number of split normalizations. Shared work is excluded. -/
structure Work where
  fields : Nat
  normalize : Nat
  deriving Repr, BEq

def dense (l : Nat) (ps : Distribution) : Work :=
  ⟨3*ps.length,2^l⟩

def compact (es : Entries) : Work :=
  ⟨6*es.length,es.length⟩

variable {l : Nat} {ps : Distribution}

theorem comparison (fits : Fits (2^l) ps) :
    let a := dense l ps
    let b := compact (entries 0 ps)
    b.normalize ≤ a.normalize ∧ (b.fields ≤ a.fields ↔ 2*b.normalize ≤ ps.length) ∧
      b.fields ≤ 6*(2^l) := by
  have le := occupancy fits
  exact ⟨le,by dsimp only [compact,dense];omega,Nat.mul_le_mul_left _ le⟩

theorem maximum {d : Description} {k : Nat} {bs : Bytes} (ok : DescriptionSpec 8 k d bs) :
    (compact (entries 0 d.weights)).fields ≤ 1536 ∧
      (compact (entries 0 d.weights)).normalize ≤ 256 := by
  obtain ⟨_,_,limit,_,_,fit⟩ := ok.valid
  have le := Nat.le_trans (occupancy fit) (Nat.pow_le_pow_right (by decide : 0 < 2) limit)
  exact ⟨Nat.mul_le_mul_left _ le,le⟩

theorem negative :
    dense 5 (List.replicate 32 1) = ⟨96,32⟩ ∧
    compact (entries 0 (List.replicate 32 1)) = ⟨192,32⟩ ∧
    Fits 32 (List.replicate 32 1) := by
  refine ⟨rfl,rfl,?_⟩
  have fit (n : Nat) : Fits n (List.replicate n 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Fits]
      exact ⟨by omega,by decide,by change 1 ≤ n+1;omega,ih⟩
  exact fit _

end RCompress.Zstd.FSE.Compact
