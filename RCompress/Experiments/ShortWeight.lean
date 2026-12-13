import RCompress.Experiments.FlatMinimum

namespace RCompress.Zstd.Huffman.WeightBound
open Wire

def word5 : Bytes := [4,224,3,193,251]
def word6 : Bytes := [4,225,7,241,253]

def list (zeros : Nat) := List.replicate zeros 0 ++ [1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outcomes :
    readWeights word5 = some (list 186,[]) ∧ readWeights word6 = some (list 252,[]) := by
  decide +kernel

theorem actual {n : Nat} {bs : Bytes} (read : readWeights bs = some (list n,[]))
    (short : n ≤ 254) : ∃ b, BookSpec b bs ∧ b.widths.length = n+2 := by
  obtain ⟨_,spec,eq⟩ := weights_iff.mp read
  rw [List.append_nil] at eq
  subst bs
  let ls := List.replicate n 0 ++ [1,1]
  have valid : Complete (list n) ls 1 := by
    have mass : total (list n) = 1 := by
      rw [total,list,List.map_append,List.map_replicate,List.sum_append,
        List.sum_replicate_nat,show weightMass 0 = 0 from rfl,Nat.mul_zero];rfl
    refine ⟨by decide,by decide,by simp [list];omega,by rw [mass];decide,by rw [mass];decide,
      1,by decide,by rw [mass],?_,by simp,?_⟩
    · simp only [list,List.forall_mem_append,List.forall_mem_singleton,List.mem_replicate];grind
    · simp [ls,list,asWidth]
  exact ⟨⟨ls,1,valid.capacity.1⟩,⟨_,spec,valid⟩,by simp [ls]⟩

theorem peakFive : ∃ b, BookSpec b word6 ∧ b.widths.length = 254 :=
  actual outcomes.2 (by decide)

theorem belowSix {b : Book} {bs : Bytes} (ok : BookSpec b bs) (short : bs.length ≤ 5) :
    b.widths.length ≤ 254 := by
  apply Nat.le_of_not_gt;intro above
  have := minimum ok above;omega

end RCompress.Zstd.Huffman.WeightBound
