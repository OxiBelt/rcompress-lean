import RCompress.Algorithms.Checkpoint.LivePositions

namespace Experiments.NFAddressStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "source,reach,blocks,totalSpan,totalKeys,duplicateBytesRemoved,dense"
  for n in [1,2,7,16,32,64] do
    for r in [0,1,3,7,11,16,29,32,64] do
      let mut blocks := 0
      let mut spanTotal := 0
      let mut keys := 0
      let mut saved := 0
      let mut dense := 0
      for d in [1:n+1] do
        for k in [1,2,3,4,8,16] do
          let ts := [Token.copy d k,Token.copy (min 64 (n+k)) 3]
          let js := addresses n r ts
          let cut := live n r ts
          let old := Credit.indices ts
          let expected := (List.range n).filter (fun j => j < cut || old.contains j)
          unless js == expected && js.length ≤ Checkpoint.span n r ts do
            throw <| IO.userError "address union"
          blocks := blocks+1
          keys := keys+js.length
          spanTotal := spanTotal+Checkpoint.span n r ts
          saved := saved+(old.length+cut-js.length)
          if js.length == Checkpoint.span n r ts then dense := dense+1
      IO.println s!"{n},{r},{blocks},{spanTotal},{keys},{saved},{dense}"

end Experiments.NFAddressStudy
