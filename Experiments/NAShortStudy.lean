import RCompress.Formats.Zlib.Preset.SmallestMessage

namespace Experiments.NAShortStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,fcheck,bytes,dictID,empty,sharedID,otherID,missing,truncations,vector"
  let d : Bytes := [1,2,1]
  let e : Bytes := [2,0,2]
  for info in [:8] do
    for flags in [:256] do
      let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*info+8),UInt8.ofNat flags] | continue
      if !h.preset then continue
      let raw := h.bytes ++ Preset.envelope d Preset.vacant []
      let accepted := Zlib.decode (some d) 0 raw == some []
      let other := Zlib.decode (some e) 0 raw == some []
      let wrong := (Zlib.decode (some []) 0 raw).isNone
      let missing := (Zlib.decode none 0 raw).isNone
      unless raw.length == 12 && accepted && other && wrong && missing do
        throw <| IO.userError "empty preset"
      for n in [:raw.length] do
        unless (Zlib.decode (some d) 0 (raw.take n)).isNone do throw <| IO.userError "truncated"
      let code := String.intercalate "." (raw.map toString)
      IO.println s!"{h.window},{h.check},{raw.length},{Adler.digest d},{accepted},{other},{wrong},{missing},{raw.length},{code}"

end Experiments.NAShortStudy
