import RCompress.Formats.Container.OffsetBatch

open RCompress RCompress.Container Gaps Gaps.Batch

namespace LBatchStudy

def values (k n i : Nat) (pos : 0 < k) : List (Fin k) :=
  (List.range n).map fun j => ⟨(i*37 + j*67 + k - 1)%k,Nat.mod_lt _ pos⟩

def test (k n : Nat) (pos : 0 < k) : IO Unit := do
  let mut blocks := 0
  let mut registers := 0
  let r := k.log2
  for seed in [0:16] do
    let xs := values k n seed pos
    let target := code xs
    unless (Choices.numbering k pos xs.length).rank ⟨xs,rfl⟩ == target.value do
      throw <| IO.userError "digits"
    for i in [0:n+1] do
      let a := code (xs.take i)
      let b := code (xs.drop i)
      unless join a b == target && combine [code [],a,code [],b] == target do
        throw <| IO.userError "join"
      blocks := blocks+1
      if k == 2^r && r*n ≤ 64 then
        let out := shifted (BitVec.ofNat 64 a.value) (BitVec.ofNat 64 b.value) (r*a.length)
        unless out.toNat == target.value do throw <| IO.userError "register"
        registers := registers+1
  IO.println s!"{k},{n},{blocks},{registers},{k^n}"

end LBatchStudy

def main : IO Unit := do
  IO.println "radix,length,boundaries,word64,states"
  for k in [1,2,3,4,8,11,16,128,256] do
    if pos : 0 < k then
      for n in [0,1,8,9,16,17,18,19,21,32,64,65] do LBatchStudy.test k n pos
    else throw <| IO.userError "base"
