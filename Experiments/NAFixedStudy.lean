import RCompress.Formats.Zlib.Preset.ProbeWire

namespace Experiments.NAFixedStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,first,last,probes,three,four,five,wireBytes,decoded"
  let all := (List.range 32768).map fun i => UInt8.ofNat (i*113+17)
  for info in [:8] do
    let w := 2^(8+info)
    let start := if info == 0 then 0 else w/2
    let mut frequency := Array.replicate 6 0
    let mut bytes := 0
    let mut decoded := 0
    for i in [start:w] do
      let raw := Preset.probe i
      let tag := (Deflate.Live.tokens .complete 8 raw).1
      match tag with
      | .done [.copy d 3] [] =>
        unless d == i+1 do throw <| IO.userError "distance"
      | _ => throw <| IO.userError "probe token"
      unless 3 ≤ raw.length && raw.length ≤ 5 do throw <| IO.userError "cost"
      bytes := bytes+raw.length
      frequency := frequency.modify raw.length Nat.succ
      if i == start || i+1 == w || i%1024 == 0 then
        let out := periodic all (i+1) 3
        for mode in [Deflate.Dynamic.Rule.complete,.canonical] do
          unless Deflate.readStream mode w all 3 (raw++[7]) == some (out,[7]) &&
              (Deflate.readStream mode w all 2 raw).isNone do throw <| IO.userError "observation"
          decoded := decoded+1
    IO.println s!"{w},{start+1},{w},{w-start},{frequency[3]?.getD 0},{frequency[4]?.getD 0},{frequency[5]?.getD 0},{bytes},{decoded}"

end Experiments.NAFixedStudy
