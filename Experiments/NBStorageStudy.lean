import RCompress.Formats.Zlib.Preset.CompactHistory

namespace Experiments.NBStorageStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "dictionary,suffix,identifier,retained,checks,tag,decision"
  for n in [0,1,16,255,256,257,511,512,1024,4096,8192,16384,32767,32768,65521,131072] do
    let tail := (List.range n).map fun i => UInt8.ofNat (i*97+i*i+19)
    let d := Preset.a tail
    let e := Preset.z tail
    let x := freeze d
    let y := freeze e
    let mut checked := 0
    for w in [0,1,3,16,256,512,1024,2048,4096,8192,16384,32768] do
      unless x.history w == retain w d && y.history w == retain w e do
        throw <| IO.userError "history"
      checked := checked+2
    unless x.identifier.toNat == Adler.digest d && x.recent.length == min d.length 32768 &&
        Signature.pair x y == Signature.tag d e do throw <| IO.userError "id"
    IO.println s!"{d.length},{n},{x.identifier.toNat},{x.recent.length},{checked},{Signature.tag d e},{Signature.pair x y}"

end Experiments.NBStorageStudy
