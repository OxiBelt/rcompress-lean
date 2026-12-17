import RCompress.Algorithms.Checkpoint.RawContinuation

namespace Experiments.NFRawStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "source,rawBudget,credit,probes,blocks,pairs,equal,mistakesUsingOnlyOutput"
  for n in [3,4,5,6] do
    let p := Deflate.Fused.policy 8
    let alphabet : List Bytes := (List.range (2^n)).map fun i =>
      (List.range n).map (fun j => if i.testBit j then 65 else 66)
    let blocks := [[],[Token.lit 0],[Token.copy n 3],[Token.copy 1 3],
      [Token.copy n 3,Token.lit 1]]
    for b in [2,3,4,5] do
      for k in [2,3] do
        let reach := Zlib.Preset.need 8 b k
        let probes := (List.range 8).map Zlib.Preset.probe |>.filter (fun raw => raw.length ≤ b)
        let mut equal := 0
        let mut pairs := 0
        let mut wrong := 0
        for ts in blocks do
          let rows := alphabet.map fun h =>
            let x := (decode p h ts).getD []
            let reads := probes.map (fun raw => Deflate.readStream .complete 8 (h++x) k raw)
            (key n reach ts h,x,reads)
          for (a,x,ra) in rows do
            for (z,y,rz) in rows do
              pairs := pairs+1
              unless (a == z) == (x == y && ra == rz) do throw <| IO.userError "raw signature"
              if a == z then equal := equal+1
              if x == y && a != z then wrong := wrong+1
        IO.println s!"{n},{b},{k},{probes.length},{blocks.length},{pairs},{equal},{wrong}"

end Experiments.NFRawStudy
