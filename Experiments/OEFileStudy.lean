import RCompress.Formats.Container.Rolling.ScheduledExtraction

namespace Experiments.OEFileStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "writer,shape,bytes,readers,attempts,accepted,refused,matched"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  for convention in [Container.Convention.main,.ordering] do
    let writer : Container.Profile := ⟨convention,false⟩
    for (label,wire) in Container.Stream.LayoutTests.files writer do
      let mut tests := 0
      let mut accepted := 0
      for reading in [Container.Convention.main,.ordering] do
        for placement in [false,true] do
          let cfg : Container.Policy := {profile := ⟨reading,placement⟩}
          for k in [0,2,3,4,8] do
            for cap in [0,3,8,16,128,wire.length] do
              let base := Container.Stream.Extraction.decode cfg std k cap [wire]
              for parts in [[wire],wire.map (fun x => [x]),[wire.take 5,[],wire.drop 5]] do
                for pol in [Strategy.terminal,.minimax,.powers] do
                  let got := Container.Rolling.decode pol cfg std k cap parts
                  unless got == base do throw <| IO.userError s!"profile {label}"
                  tests := tests+1
                  if got.isSome then accepted := accepted+1
      let name := if convention == .main then "main" else "ordering"
      IO.println s!"{name},{label},{wire.length},4,{tests},{accepted},{tests-accepted},{tests}"

end Experiments.OEFileStudy
