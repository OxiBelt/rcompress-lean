import RCompress.Formats.Zlib.Preset.CommonTrailer

namespace Experiments.NCAlignedStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  let h := Zlib.Header.make 0 true
  let d : Bytes := [1,2,1]
  let e : Bytes := [2,0,2]
  let db := Catalogue.compile [d,e]
  IO.println "repetitions,raw,output,identifier,trailer,addresses,distinct,ambiguous"
  for n in [1,2,3,4,8,16,31,63,86,128,256,512] do
    let ts := List.replicate n (Token.copy 3 3)
    let x := (List.replicate n d).flatten
    let y := (List.replicate n e).flatten
    let raw := Deflate.serializeFixed ts
    let wire := h.bytes ++ Preset.envelope d raw x
    let seen := Credit.indices ts
    let answer := Catalogue.decode db x.length wire
    unless x != y && x.length == y.length && Adler.digest x == Adler.digest y &&
        Zlib.decode (some d) x.length wire == some x &&
        Zlib.decode (some e) x.length wire == some y &&
        Credit.pack ts d != Credit.pack ts e && seen.length == 3 && answer == .ambiguous do
      throw <| IO.userError "trailer"
    IO.println s!"{n},{raw.length},{x.length},{Adler.digest d},{Adler.digest x},{seen.length},{x != y},{answer == .ambiguous}"

end Experiments.NCAlignedStudy
