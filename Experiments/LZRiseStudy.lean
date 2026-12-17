import RCompress.Formats.Shared.Search.Share.RisingCredit

namespace Experiments.LZRiseStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "population,loads,batches,later,observations,exceptional"
  for w in [0,1,2,3,4,8,16,32,64,256,32768] do
    let mut found := 0
    let mut total := 0
    for t in [0:256] do
      for r in [:17] do
        let a : RowLoad := ⟨t,r⟩
        for k in [2:18] do
          for next in [k+1,2*k,64] do
            let lo := amount w k a
            if lo ≤ w && lo < amount w next a then
              unless w == 2 && t == 1 && r == 1 && k == 2 && lo == w do
                throw <| IO.userError "exception"
              found := found+1
            total := total+1
    IO.println s!"{w},{256*17},16,3,{total},{found}"

end Experiments.LZRiseStudy
