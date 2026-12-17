import RCompress.Formats.Zlib.Preset.ExposedHistory

namespace Experiments.NAViewStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,histories,pairs,same,distinct,knownShort,classes"
  let alphabet := (List.range 7).flatMap fun n => (List.range (2^n)).map fun i =>
    (List.range n).map fun j => if i.testBit j then (65 : UInt8) else 66
  for w in [:9] do
    let mut count := 0
    let mut short := 0
    for h in alphabet do
      for g in alphabet do
        let eq := retain w h == retain w g
        let ref := (List.range w).all fun i => Preset.slot h i == Preset.slot g i
        unless eq == ref do throw <| IO.userError "visible slots"
        if eq then count := count + 1
        if !eq && h.length != g.length && min h.length g.length < w then short := short+1
    let keys := (alphabet.map (retain w)).eraseDups
    IO.println s!"{w},{alphabet.length},{alphabet.length^2},{count},{alphabet.length^2-count},{short},{keys.length}"

end Experiments.NAViewStudy
