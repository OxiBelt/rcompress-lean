import RCompress.Formats.Zlib.Preset.HistorySeparation

namespace Experiments.NADiffStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "index,distance,rawBytes,probe,shorterMissing,changedByte,overlap"
  for i in [0,1,2,3,7,15,16,31,127,255,256,511,512,1023,1024,2047,2048,
      4095,4096,8191,8192,16383,16384,32767] do
    let shared : Bytes := List.replicate i 99
    let h := 65::shared
    let g := 66::shared
    let p := Preset.probe i
    let x := Preset.run .complete 32768 h i
    let y := Preset.run .complete 32768 g i
    let z := Preset.run .complete 32768 shared i
    let a := Preset.observeAt .complete 32768 h i
    let b := Preset.observeAt .complete 32768 g i
    unless x.isSome && y.isSome && z.isNone && x != y && a == some 65 && b == some 66 do
      throw <| IO.userError "separation"
    let raw := String.intercalate "." (p.map toString)
    IO.println s!"{i},{i+1},{p.length},{raw},{z.isNone},{x != y},{decide (i < 2)}"

end Experiments.NADiffStudy
