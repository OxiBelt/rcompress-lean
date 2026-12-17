import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.RegistryReport

namespace Experiments.NHReportStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "slot,case,credit,wire,partitions,status"
  let c := Contract.mk httpMax .inclusive .assigned (fun _ => none)
  let entry := Entry.mk 43013 (.raw 43013 [1,2,3,4,5,6,7,8])
  let .ok s := provision c [entry] | throw <| IO.userError "configuration"
  let x : Bytes := [10,11,12,13]
  for id in [0,13,43013,43014,2^31] do
    let raw := Dict.frame id [selectBlock true x] true x
    let edited := raw.set (raw.length-1) (raw.getLast?.getD 0 + 1)
    for (label,wire) in [("full",raw),("short",raw.dropLast),("checksum",edited),
        ("lead",0::raw),("twice",raw++raw)] do
      for k in [0,3,4,7,8] do
        let spec := Report.file s.settings k [wire]
        let status := match spec with
          | .ok _ => "ok"
          | .error f => f.code
        for i in [0:wire.length+1] do
          let parts := [[],wire.take i,[],wire.drop i]
          match s.file k parts,spec with
          | .ok a,.ok b =>
            unless a == b do throw <| IO.userError "series bytes"
          | .error a,.error b =>
            unless a == b do throw <| IO.userError "fault identity"
          | _,_ => throw <| IO.userError "different outcomes"
        IO.println s!"{id},{label},{k},{wire.length},{wire.length+1},{status}"

end Experiments.NHReportStudy
