import RCompress.Formats.Zstd.Catalogue.CatalogueEcho

namespace Experiments.NHEchoStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "rule,slot,distance,output,wire,partitions,accepted,oneShort"
  let ids := [1,13,32768,43013,65536,2^31,2^32-1]
  let data := fun id : Nat => (List.range 16).map (fun i => (id+i*17+id/256).toUInt8)
  let distance := fun id : Nat => id%16+1
  let entries := ids.map (fun id => namedFile id (distance id) (data id))
  for rule in [WindowRule.rfc,.inclusive] do
    let title := match rule with
      | .rfc => "rfc"
      | .inclusive => "inclusive"
    let c := Contract.mk httpMax rule .localUse (fun _ => none)
    let .ok store := provision c entries | throw <| IO.userError "formatted launch"
    for id in ids do
      for n in [3,4,7,13,127,258,1024] do
        let some wire := Dict.Echo.command id n | throw <| IO.userError "command"
        let target := Dict.Echo.target (data id) (distance id) n
        let mut accepted := 0
        let mut limited := 0
        for i in [0:wire.length+1] do
          let pieces := [wire.take i,[],wire.drop i]
          match store.file n pieces,store.file (n-1) pieces with
          | .ok xs,.error (.output ..) =>
            unless xs == target do throw <| IO.userError "period"
            accepted := accepted+1
            limited := limited+1
          | _,_ => throw <| IO.userError "credit"
        IO.println s!"{title},{id},{distance id},{n},{wire.length},{wire.length+1},{accepted},{limited}"

end Experiments.NHEchoStudy
