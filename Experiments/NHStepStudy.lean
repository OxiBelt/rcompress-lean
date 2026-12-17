import RCompress.Formats.Zstd.Dict.DictId
import RCompress.Formats.Zstd.Catalogue.RegistryStart

namespace Experiments.NHStepStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "window,requested,slot,status,fixed131072Status"
  let es := [Entry.mk 13 (.raw 13 (List.replicate 8 9)),
    Entry.mk 43013 (.raw 43013 (List.replicate 8 10))]
  for maxWindow in [1024,131072,httpMax] do
    let c := Contract.mk maxWindow .inclusive .assigned (fun i =>
      if i == 13 then some (.raw 13 (List.replicate 8 9)) else none)
    let .ok s := provision c es | throw <| IO.userError "config"
    for requested in [1024,131072,httpMax,httpMax+1] do
      for id in [0,1,13,32767,32768,43013,2^31] do
        let h := Header.mk requested id none false
        let status := match s.beginFrame 64 (some h) with
          | .ok _ => "opened"
          | .error f => f.code
        let expected := if maxWindow < requested then "ZSTD_WINDOW_LIMIT"
          else if [0,13,43013].contains id then "opened"
          else if Reserved id then "ZSTD_UNREGISTERED_DICTIONARY"
          else "ZSTD_MISSING_DICTIONARY"
        unless status == expected do throw <| IO.userError "window priority"
        let mut cursor := Incremental.initial 64
        let mut steps := 0
        let mut after := "opened"
        let raw := (Dict.frameHeader id false).bytes
        for b in raw do
          steps := steps+1
          match s.step cursor b with
          | .ok (v,_) => cursor := v
          | .error f => after := f.code;break
        unless steps == raw.length &&
            after == (if maxWindow < 131072 then "ZSTD_WINDOW_LIMIT" else
              if [0,13,43013].contains id then "opened" else
              if Reserved id then "ZSTD_UNREGISTERED_DICTIONARY" else "ZSTD_MISSING_DICTIONARY") do
          throw <| IO.userError "byte startup"
        IO.println s!"{maxWindow},{requested},{id},{status},{after}"

end Experiments.NHStepStudy
