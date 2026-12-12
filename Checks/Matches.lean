import Checks.Common

namespace Checks
open RCompress LZ

def indexedMatches : IO Unit := do
  for xs in [[],[4],[1,2,1,2,1,2,1],List.replicate 33 0,Experiments.Depth.trap] do
    for history in [[],[1,2,1,2],xs] do
      let data := (history ++ xs).toArray
      for slots in [0,1,4,127] do
        let index := HashIndex.build slots data
        verify "index size" (index.size == data.size)
        for i in [:data.size] do
          let key := HashIndex.hash slots data
          verify "collision order" (HashIndex.row index i == HashIndex.earlier key (key i) i)
        for depth in [0,1,8,64] do
          let ts := Graph.encode Deflate.limits slots depth history xs
          verify "bounded history round trip" (LZ.decode Deflate.limits history ts == some xs)
          let enc := Deflate.serializeFixed ts
          verify "fixed-size equation" (enc.length == (Deflate.fixedBits ts+7)/8)
          verify "fixed wire round trip" (Deflate.inflateFixed history xs.length enc == some xs)
  for n in [1:33] do
    let a := ((List.replicate n 0) ++ [1] ++ List.replicate (n+1) 0 : Bytes).toArray
    for k in [:n+2] do
      let full := compareAt a 0 (n+1) (n+1)
      verify "suffix guard" (longer a 0 (n+1) k (n+1) == if k < full then full else 0)
      let actual := probes a 0 (n+1) k (n+1)
      verify "probe count" (actual ≤ n+1 && actual ≤ checked a 0 (n+1) (n+1)+1)
  IO.println "Indexed match rows, dictionary offsets, guarded comparisons and fixed wire passed"

end Checks
