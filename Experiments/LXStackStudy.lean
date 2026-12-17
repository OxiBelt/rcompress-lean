import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Search.OrderedSearch

namespace Experiments.LXStackStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let ts := Saturated.bank.expand
  let mk := fun i =>
    let xs := [UInt8.ofNat (128+i),65,66,67,UInt8.ofNat (128+i),97,98,99]
    Dictionary.mk (Words.expand ⟨1 :: List.replicate 27 0,xs⟩) ts
  IO.println "dictionaries,target,expected,id,queries,limit"
  for k in [1,2,4,8,16,32,64] do
    let ds := (List.range k).map mk
    let ss := ordered fewer ds 4
    for j in [0,k/2,k-1,k] do
      let out := [UInt8.ofNat (128+j),65,66,67]
      let found := Length.first out ss
      let expected := if j < k then some (510*j) else none
      let q := work fewer ds out
      unless found == expected && q == 2*min (j+1) k do throw <| IO.userError "routing"
      IO.println s!"{k},{j},{expected.map toString |>.getD "-"},{found.map toString |>.getD "-"},{q},{255*k}"

end Experiments.LXStackStudy
