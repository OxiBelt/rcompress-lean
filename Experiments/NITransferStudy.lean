import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Relabel.RelabelFrame

namespace Experiments.NITransferStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "source,target,wireCases,grants,success,rejected"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let data : Bytes := [11,12,13,14,15,16,17,18]
  for id in [1,43013,65536,2^31] do
    let .ok a := provision c [namedFile id 3 data] | throw <| IO.userError "source"
    for dst in [0,1,43013,2^31,2^32-1] do
      let target := {namedFile (max 1 dst) 3 data with slot := dst}
      let .ok b := provision c [target] | throw <| IO.userError "destination"
      unless compatible a.settings b.settings id dst do throw <| IO.userError "matching state"
      let mut accepted := 0
      let mut rejected := 0
      let mut wires := 0
      for n in [3,7,8,17,128] do
        let some wire := Dict.Echo.command id n | throw <| IO.userError "emit"
        let some (.standard h bs _,[]) := readFrame wire | throw <| IO.userError "input"
        for ch in [false,true] do
          for sum in [none,some 0,some (XXH.checksum (Dict.Echo.target data 3 n))] do
            let old := {h with checksum := ch}
            wires := wires+1
            for k in [0,2,n-1,n,n+1] do
              let x := decodeFrame a.settings k (.standard old bs sum)
              let y := decodeFrame b.settings k (.standard (Relabel.rename old dst) bs sum)
              unless x == y do throw <| IO.userError "behavior"
              if x.isSome then accepted := accepted+1 else rejected := rejected+1
      IO.println s!"{id},{dst},{wires},{accepted+rejected},{accepted},{rejected}"

end Experiments.NITransferStudy
