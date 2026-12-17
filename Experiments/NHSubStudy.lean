import RCompress.Formats.Zstd.Catalogue.AssignedSubstitution

namespace Experiments.NHSubStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "id,period,bytePairs,assignedMatches,substitutionsRejected,localAlternates"
  for id in [1,13,32767,2^31,2^32-1] do
    let some wire := Dict.Echo.command id 17 | throw <| IO.userError "echo"
    for distance in [1,3,7,8] do
      let file := fun b => namedFile id distance (List.replicate 8 b)
      let values : Bytes := [0,65,66,254,255]
      let mut equal := 0
      let mut refused := 0
      let mut different := 0
      for a in values do
        let cfg := Contract.mk httpMax .inclusive .assigned (fun i =>
          if i == id then some (file a).src else none)
        for b in values do
          let item := file b
          let result := provision cfg [item]
          unless result.isOk == (a == b) do throw <| IO.userError "assigned identity"
          match result with
          | .ok s =>
            unless (s.file 17 [wire]).toOption == some (List.replicate 17 a) do
              throw <| IO.userError "registered file"
            equal := equal+1
          | .error (.refused i) =>
            unless i == id do throw <| IO.userError "refused label"
            refused := refused+1
          | _ => throw <| IO.userError "wrong rejection"
          let .ok s := provision {cfg with scope := .localUse} [item]
            | throw <| IO.userError "private setup"
          let .ok xs := s.file 17 [wire] | throw <| IO.userError "private run"
          unless xs == List.replicate 17 b do throw <| IO.userError "period"
          if xs != List.replicate 17 a then different := different+1
      IO.println s!"{id},{distance},{values.length^2},{equal},{refused},{different}"

end Experiments.NHSubStudy
