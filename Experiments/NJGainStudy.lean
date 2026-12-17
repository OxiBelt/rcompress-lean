import RCompress.Formats.Zstd.Catalogue.Allocation.PriceExchange

namespace Experiments.NJGainStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "cheaper,dearer,orderedCounts,improves,ties,byteGain"
  let fees := [0,1,2,4]
  for a in fees do
    for b in fees do
      if a ≤ b then
        let mut win := 0
        let mut tie := 0
        let mut saved := 0
        for u in [0:257] do
          for v in [0:u+1] do
            let before := invoice id [u,v] [b,a]
            let after := invoice id [u,v] [a,b]
            unless after+(u-v)*(b-a) == before do throw <| IO.userError "gain"
            if after < before then win := win+1 else tie := tie+1
            saved := saved+(before-after)
        IO.println s!"{a},{b},{win+tie},{win},{tie},{saved}"

end Experiments.NJGainStudy
