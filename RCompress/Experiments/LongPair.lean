import RCompress.Cost.LongMultiplicity

namespace RCompress.Deflate.Describe.Number.Cache

def witness : Dynamic.Books :=
  ⟨List.replicate 141 0 ++ [1] ++ List.replicate 114 0 ++ [1],[0],by decide +kernel,by decide +kernel⟩

theorem legal : Dynamic.CountsOK witness ∧
    Dynamic.Legal .complete witness.literals witness.distances := by
  unfold Dynamic.CountsOK Dynamic.Legal
  decide +kernel

theorem realizable : ∃ head, Dynamic.HeaderSpec .complete witness head := by
  obtain ⟨_,_,ok⟩ := Dynamic.write_exists legal.1 legal.2
  exact ⟨_,ok⟩

theorem tight : extra 1 0 0 (batches (Joint.input witness)) = 1 := by decide +kernel

def synthetic := [Batch.mk 0 140,Batch.mk 1 0,Batch.mk 0 140]

theorem unmarked :
    (data synthetic).length = 283 ∧ extra 1 0 0 synthetic = 2 ∧
      PrefixCode.width (data synthetic) 256 = 0 := by decide +kernel

end RCompress.Deflate.Describe.Number.Cache
