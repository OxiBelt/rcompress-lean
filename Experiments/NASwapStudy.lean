import RCompress.Formats.Zlib.Preset.HeaderReplacement

namespace Experiments.NASwapStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "cinfo,window,flag,preset,common,bytes,output,suffix,exact"
  for info in [:8] do
    let w := 2^(8+info)
    let suffix : Bytes := List.replicate w 65
    let a := [1,2,1] ++ suffix
    let b := [2,0,2] ++ suffix
    unless Adler.digest a == Adler.digest b && a != b && retain w a == retain w b do
      throw <| IO.userError "catalogue"
    for flags in [:256] do
      let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*info+8),UInt8.ofNat flags] | continue
      let out : Bytes := [65,65,65]
      let body := if h.preset then Preset.envelope a (Preset.probe (w-1)) out
                  else Deflate.store out ++ Wire.big 4 (Adler.digest out)
      let file := h.bytes ++ body
      let rest : Bytes := [7,9,11]
      let y := Zlib.read (some a) 3 (file++rest)
      let z := Zlib.read (some b) 3 (file++rest)
      unless y == some (out,rest) && y == z && Zlib.decode (some b) 3 file == some out &&
          (Zlib.decode none 3 file).isSome == !h.preset do throw <| IO.userError "replacement"
      IO.println s!"{info},{w},{flags},{h.preset},{w},{file.length},{out.length},{rest.length},{y == z}"

end Experiments.NASwapStudy
