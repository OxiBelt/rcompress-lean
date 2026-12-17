import RCompress.Formats.Zlib.Preset.UniversalReplacement

namespace Experiments.NAIffStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,raw,output,retained,histories,classes,pairs,equal"
  let alphabet := (List.range 7).flatMap fun n => (List.range (2^n)).map fun i =>
    (List.range n).map fun j => if i.testBit j then (65 : UInt8) else 66
  for w in [0,1,2,3,4,5,6,8] do
    for b in [2,3,4,5] do
      for k in [2,3] do
        let cuts := (List.range w).filter fun i => (Preset.probe i).length ≤ b
        let r := Preset.need w b k
        let summary := alphabet.map fun h =>
          let seen := cuts.map fun i => Deflate.readStream .complete w h k (Preset.probe i)
          (retain r h,seen)
        let mut eq := 0
        for (h,a) in summary do
          for (g,z) in summary do
            unless (h == g) == (a == z) do throw <| IO.userError "not exact"
            if a == z then eq := eq+1
        let groups := (summary.map Prod.fst).eraseDups.length
        IO.println s!"{w},{b},{k},{r},{alphabet.length},{groups},{alphabet.length^2},{eq}"

end Experiments.NAIffStudy
