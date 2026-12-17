import RCompress.Formats.Brotli.Snapshots.Pages.BitSlabs

namespace Experiments.MLCodecStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "size,width,symbol,pages,dataBytes,directoryBytes,accepted"
  for n in [0,1,7,8,15,127,513,2048,32768,65535,65536] do
    for p in [64,127,256] do
      for v in [0,1,7,15,255] do
        let xs := List.replicate n v
        let pieces := Page.slabs p xs
        let data := (Narrow.join pieces).length
        let result := Narrow.flatten pieces
        unless data ≤ n && result.isSome == (data < 65536) do
          throw <| IO.userError "extent"
        if let some flat := result then
          unless flat.directory.size == 3*pieces.length && flat.data.size == data do
            throw <| IO.userError "shape"
        IO.println s!"{n},{p},{v},{pieces.length},{data},{3*pieces.length},{result.isSome}"

end Experiments.MLCodecStudy
