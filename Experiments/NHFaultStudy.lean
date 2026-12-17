import RCompress.Formats.Zstd.Catalogue.FailureSummary

namespace Experiments.NHFaultStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "profile,slots,requests,accepted,missing,reserved,permissionLookups"
  let row := fun i => Entry.mk i (.raw i (List.replicate 8 (i%251).toUInt8))
  let requests := [0,1,13,14,15,16,255,256,32767,32768,65535,65536,2^31-1,2^31,2^32-1]
  for scope in [Scope.localUse,.assigned,.strict] do
    let title := match scope with
      | .localUse => "local"
      | .assigned => "assigned"
      | .strict => "strict"
    let c := Contract.mk httpMax .rfc scope (fun id =>
      if [1,13,32767,2^31].contains id then some (row id).src else none)
    for n in [0:requests.length+1] do
      let es := ((requests.take n).map row).filter (fun e => approval c e.slot e.src)
      let .ok t := Catalogue.compile c es | throw <| IO.userError "prepare"
      let mut accepted := 0
      let mut missing := 0
      let mut reserved := 0
      for id in requests do
        match Catalogue.request c t id,Report.choose (installedPolicy c t) id with
        | .ok d,.ok e =>
          unless d.id == e.id && d.content == e.content do throw <| IO.userError "chosen"
          accepted := accepted+1
        | .error (.reserved a),.error (.reserved b) =>
          unless a == b && a == id do throw <| IO.userError "reserved id"
          reserved := reserved+1
        | .error (.missing a),.error (.missing b) =>
          unless a == b && a == id do throw <| IO.userError "missing id"
          missing := missing+1
        | _,_ => throw <| IO.userError "different status"
      IO.println s!"{title},{es.length},{requests.length},{accepted},{missing},{reserved},{missing+reserved}"

end Experiments.NHFaultStudy
