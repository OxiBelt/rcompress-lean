import RCompress.Formats.Zlib.Preset.AmbiguityCases

namespace Experiments.NCDataStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "window,flags,bytes,credits,shorter,conflicts,singletons"
  let ds : List Bytes := [[1,2,1],[2,0,2]]
  let db := Catalogue.compile ds
  for i in [:8] do
    for flags in [:256] do
      let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*i+8),UInt8.ofNat flags] | continue
      if !h.preset then continue
      let src := Preset.echo h [1,2,1]
      let mut attempts := 0
      let mut conflicts := 0
      for len in [:src.length+1] do
        for k in [:5] do
          let x := Catalogue.decode db k (src.take len)
          unless (x == .ambiguous) == (len == 13 && 3 ≤ k) do throw <| IO.userError "bound"
          if x == .ambiguous then conflicts := conflicts+1
          if len < src.length then attempts := attempts+1
      let mut singletons := 0
      for d in ds do
        unless Catalogue.decode (Catalogue.compile [d]) 3 src == .single d do
          throw <| IO.userError "lost dictionary"
        singletons := singletons+1
      IO.println s!"{h.window},{flags},{src.length},{5},{attempts},{conflicts},{singletons}"

end Experiments.NCDataStudy
