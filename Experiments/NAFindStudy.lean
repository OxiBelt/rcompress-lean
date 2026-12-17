import RCompress.Formats.Zlib.Preset.FirstDifference

namespace Experiments.NAFindStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "cap,pairs,equal,missing,value,firstTotal"
  let histories := (List.range 7).flatMap fun n => (List.range (2^n)).map fun i =>
    (List.range n).map fun j => if i.testBit j then (65 : UInt8) else 66
  for cap in [0,1,2,3,4,5,6,7,8,16] do
    let mut equal := 0
    let mut missing := 0
    let mut different := 0
    let mut total := 0
    for h in histories do
      for g in histories do
        let span := Preset.shared cap h g
        let first := (List.range cap).find? fun i => Preset.slot h i != Preset.slot g i
        unless first.getD cap == span do throw <| IO.userError "first difference"
        if span == cap then equal := equal+1
        else if span ≥ min h.length g.length then missing := missing+1
        else different := different+1
        total := total+span
    IO.println s!"{cap},{histories.length^2},{equal},{missing},{different},{total}"
  let tail : Bytes := List.replicate 32768 7
  unless Preset.shared 32768 tail tail == 32768 &&
      Preset.shared 32768 tail (tail.drop 1) == 32767 do throw <| IO.userError "limit"

end Experiments.NAFindStudy
