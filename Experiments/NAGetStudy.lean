import RCompress.Formats.Zlib.Preset.FirstObservation

namespace Experiments.NAGetStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,histories,probes,present,missing,overlaps,tooFar"
  let histories := (List.range 8).flatMap fun n => (List.range (2^n)).map fun i =>
    (List.range n).map fun j => if i.testBit j then (65 : UInt8) else 66
  for w in [1,2,3,4,5,6,7,8,16] do
    let mut present := 0
    let mut missing := 0
    let mut overlap := 0
    let mut far := 0
    for h in histories do
      for i in [:w+1] do
        let head := Preset.observeAt .complete w h i
        let x := Preset.run .complete w h i
        let expected := if i < min w h.length then h[h.length-(i+1)]? else none
        unless head == expected && x.isSome == head.isSome do throw <| IO.userError "first byte"
        if i == w then far := far+1
        else if let some out := x then
          unless out.length == 3 do throw <| IO.userError "length"
          present := present+1
          if i < 2 then overlap := overlap+1
        else missing := missing+1
    IO.println s!"{w},{histories.length},{histories.length*(w+1)},{present},{missing},{overlap},{far}"

end Experiments.NAGetStudy
