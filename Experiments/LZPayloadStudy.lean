import RCompress.Formats.Shared.Search.Share.PricedWriter

namespace Experiments.LZPayloadStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Witness.file
  let b := Shared.Search.band Witness.dictionary 4
  let js := Witness.jobsHere
  let weightings : List Weights := [{},⟨3,4,1,5,6⟩,⟨1,1,8,2,4⟩,⟨0,0,0,0,0⟩]
  let sample := Witness.work.eraseDups ++ [[0],[],[2,100,101,102,103]]
  let tests := [[],Witness.work,[[0]],Witness.work.take 1,Witness.work.drop 1,sample]
  let ref := Share.index (Share.static .scan) s f
  IO.println "workload,tariff,volume,trained,probes,success,cost,shared,kept"
  for (targets,t) in tests.zipIdx do
    for (u,m) in weightings.zipIdx do
      for k in [0,1,2,3,4,5,8,16] do
        let train := batches targets k
        let ps := prices u b.size 4 train
        let a := trained u train
        let r := trainedTie u train
        let aa := a b 4 js
        let rr := r b 4 js
        let ix := Share.index a s f
        let iy := Share.index r s f
        let mut ok := 0
        unless quote ps js aa == quote ps js rr do throw <| IO.userError "cost"
        for out in sample do
          let expected := ref.write out
          unless ix.write out == expected && iy.write out == expected do throw <| IO.userError "wire"
          if expected.isSome then ok := ok+1
        IO.println s!"{t},{m},{k},{train.length},{sample.length},{ok},{quote ps js aa},{Share.active aa js},{Share.active rr js}"

end Experiments.LZPayloadStudy
