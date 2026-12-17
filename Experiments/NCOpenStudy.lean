import RCompress.Formats.Zlib.Preset.ReadOpening

namespace Experiments.NCOpenStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "cmf,candidates,badHeader,bare,preset,partialIDs,decodes"
  let ds : List Bytes := [[],[1,2,1],[2,0,2]]
  for f in [:256] do
    let mut invalid := 0
    let mut bare := 0
    let mut requested := 0
    let mut partialId := 0
    for v in [:256] do
      let pair := [UInt8.ofNat f,UInt8.ofNat v]
      unless Catalogue.oracle ds 0 pair == .absent do throw <| IO.userError "truncation"
      match Zlib.Header.read pair with
      | none => invalid := invalid+1
      | some (h,_) =>
        if h.preset then
          requested := requested+1
          for k in [:4] do
            let src := pair ++ List.replicate k 0
            unless Catalogue.oracle ds 3 src == .absent do throw <| IO.userError "partial ID"
            partialId := partialId+1
        else
          let out : Bytes := [0,65,255]
          let data := pair ++ Deflate.store out ++ Wire.big 4 (Adler.digest out)
          unless Catalogue.oracle ds 3 data == .single out &&
              Catalogue.oracle [] 3 data == .single out do throw <| IO.userError "bare"
          bare := bare+1
    IO.println s!"{f},{256},{invalid},{bare},{requested},{partialId},{bare*2}"

end Experiments.NCOpenStudy
