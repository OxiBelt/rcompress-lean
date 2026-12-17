import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.Relabel.PrefixRewrite

namespace Experiments.NIPatchStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "from,to,files,originalBytes,patchedBytes,keptSuffix"
  for id in [0,1,255,256,65535,65536,2^32-1] do
    for dst in [0,1,13,65535,65536,2^32-1] do
      let mut before := 0
      let mut after := 0
      let mut kept := 0
      let mut cases := 0
      for n in [0,1,2,7,64,255] do
        for hash in [false,true] do
          let xs := (List.range n).map (fun i => (19*i+41).toUInt8)
          let file := Dict.frame id [selectBlock true xs] hash xs
          let some next := Relabel.patch dst file | throw <| IO.userError "patch"
          let some (u,x) := peel file | throw <| IO.userError "old fields"
          let some (v,y) := peel next | throw <| IO.userError "new fields"
          unless x == y && v == retag u dst && (readFrame next).isSome do
            throw <| IO.userError "retained data"
          unless next.length+Relabel.charge id == file.length+Relabel.charge dst &&
              (Relabel.patch (2^32) file).isNone do throw <| IO.userError "size"
          cases := cases+1
          kept := kept+x.length
          before := before+file.length
          after := after+next.length
      IO.println s!"{id},{dst},{cases},{before},{after},{kept}"

end Experiments.NIPatchStudy
