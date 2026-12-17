import RCompress.Formats.Zlib.Preset.PresetEnvelope

namespace Experiments.NAHeaderStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "cinfo,window,level,check,raw,zlib,dictLength,retained,decoded,wrongID,short"
  let mut cases := 0
  for i in [:8] do
    let w := 2^(8+i)
    let d : Bytes := 1::List.replicate w 97
    for f in [:256] do
      let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*i+8),UInt8.ofNat f] | continue
      if !h.preset then continue
      let y := periodic d w 3
      let raw := Preset.probe (w-1)
      let file := h.bytes ++ Preset.envelope d raw y
      let yes := Zlib.decode (some d) 3 file == some y
      let no := (Zlib.decode (some (retain w d)) 3 file).isNone
      let short := (Zlib.decode (some d) 2 file).isNone
      unless yes && no && short && file.length == raw.length+10 && h.window == w do
        throw <| IO.userError "envelope"
      cases := cases+1
      IO.println s!"{i},{w},{h.level},{h.check},{raw.length},{file.length},{d.length},{w},{yes},{no},{short}"
  unless cases == 34 do throw <| IO.userError "headers"

end Experiments.NAHeaderStudy
