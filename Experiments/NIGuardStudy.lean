import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Relabel.CheckedRewrite

namespace Experiments.NIGuardStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "slot,target,profile,attempts,abbreviated,accepted,rejected"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let data : Bytes := [5,6,7,8,9,10,11,12]
  for id in [1,65535,65536,2^32-1] do
    let .ok a := provision c [namedFile id 3 data] | throw <| IO.userError "source"
    for dst in [0,1,65535,65536] do
      for changed in [false,true] do
        let target := {namedFile (max dst 1) (if changed then 4 else 3) data with slot := dst}
        let .ok b := provision c [target] | throw <| IO.userError "target"
        let some wire := Dict.Echo.command id 17 | throw <| IO.userError "echo"
        let mut good := 0
        let mut bad := 0
        let mut smaller := 0
        for f in [wire,wire.dropLast,wire++[0],wire++wire,[]] do
          for k in [0,16,17,18,32] do
            let result := Relabel.checked a.settings b.settings k dst f
            unless result.isSome == (f == wire && !changed && 17 ≤ k) do
              throw <| IO.userError "admission"
            if let some new := result then
              unless (a.file k [f]).toOption == (b.file k [new]).toOption do
                throw <| IO.userError "transfer"
              if new.length < f.length then smaller := smaller+1
              good := good+1
            else bad := bad+1
        let form := if changed then "changed" else "equivalent"
        IO.println s!"{id},{dst},{form},{good+bad},{smaller},{good},{bad}"

end Experiments.NIGuardStudy
