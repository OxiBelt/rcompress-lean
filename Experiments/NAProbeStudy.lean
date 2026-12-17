import RCompress.Formats.Zlib.Preset.ObservedBody

namespace Experiments.NAProbeStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,flags,index,history,identifier,rawBytes,fileBytes,acceptedA,acceptedB,different,vector"
  for info in [:8] do
    let w := 2^(8+info)
    let flag := (32+(31-(256*(16*info+8)+32)%31)%31)
    let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*info+8),UInt8.ofNat flag] |
      throw <| IO.userError "opening"
    for i in [0,1,2,15,16,255,256,4095,4096,w-1].eraseDups do
      if i ≥ w then continue
      let last : Bytes := List.replicate i 99
      let d := [1,2,1] ++ last
      let e := [2,0,2] ++ last
      let out := periodic d (i+1) 3
      let raw := Preset.probe i
      let frame := h.bytes ++ Preset.envelope d raw out
      let a := Zlib.decode (some d) 3 frame
      let b := Zlib.decode (some e) 3 frame
      unless Adler.digest d == Adler.digest e && a == some out && a != b && frame.length ≤ 15 do
        throw <| IO.userError "separation"
      let vec := String.intercalate "." (frame.map toString)
      IO.println s!"{w},{flag},{i},{d.length},{Adler.digest d},{raw.length},{frame.length},{a.isSome},{b.isSome},{a != b},{vec}"

end Experiments.NAProbeStudy
