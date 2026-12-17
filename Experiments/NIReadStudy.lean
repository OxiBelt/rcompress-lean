import RCompress.Formats.Zstd.Catalogue.Relabel.ParsedEnvelope

namespace Experiments.NIReadStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "payloadBytes,descriptors,complete,incompleteOrReserved,largestTail"
  for n in [0:21] do
    let mut ok := 0
    let mut peak := 0
    for code in [0:256] do
      let bs := magic ++ [code.toUInt8] ++ (List.range n).map (fun i => (i*83+code).toUInt8)
      let raw := peel bs
      unless raw.map (fun x => (x.1.meaning,x.2)) == readHeader bs do
        throw <| IO.userError "meaning"
      if let some (h,tail) := raw then
        unless bs == h.bytes ++ tail && h.bytes.length ≤ 18 do
          throw <| IO.userError "header separation"
        ok := ok+1
        peak := max peak tail.length
    IO.println s!"{n},256,{ok},{256-ok},{peak}"

end Experiments.NIReadStudy
