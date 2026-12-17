import RCompress.Algorithms.Checkpoint.RawKeyMinimum

namespace Experiments.NFWitnessStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "distance,emitted,prior,firstOffset,shortestInput,wire,leftOutput,rightOutput"
  let w := 32768
  let p := Deflate.Fused.policy w
  for d in [1,2,3,4,15,16,17,18,4095,4096,4097,4098,32767,32768] do
    for m in [0,1,3,13] do
      if m < d then
        let h : Bytes := 65 :: List.replicate (d-m-1) 19
        let g : Bytes := 66 :: List.replicate (d-m-1) 19
        let ts := List.replicate m (Token.lit 77)
        let some x := decode p h ts | throw <| IO.userError "block"
        let i := Zlib.Preset.shared w (h++x) (g++x)
        let raw := Zlib.Preset.probe i
        let some (left,[]) := Deflate.readStream .complete w (h++x) 3 raw
          | throw <| IO.userError "left"
        let some (right,[]) := Deflate.readStream .complete w (g++x) 3 raw
          | throw <| IO.userError "right"
        unless i+1 == d && left[0]? == some 65 && right[0]? == some 66 do
          throw <| IO.userError "observable"
        for b in [2,3,4,5] do
          let r := Zlib.Preset.need w b 3
          let same := key h.length r ts h == key g.length r ts g
          unless same == decide (b < raw.length) do throw <| IO.userError "minimal"
        let text := fun bs : Bytes => String.intercalate "-" (bs.map toString)
        IO.println s!"{d},{m},{h.length},{i},{raw.length},{text raw},{text left},{text right}"

end Experiments.NFWitnessStudy
