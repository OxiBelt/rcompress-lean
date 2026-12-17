import RCompress.Formats.Container.Rolling.ResolveChannel

namespace Experiments.OEStartStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "kind,scenarios,accepted,refused,keep,matched"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  for kind in [Container.Kind.metadata,.data .whole ⟨false,none⟩,.repeated true,.repeated false] do
    let mut tests := 0
    let mut accepted := 0
    let mut kept := 0
    for pol in [Strategy.terminal,.minimax,.powers] do
      let a := start pol 7 std.context src false
      let b := Container.Channel.init std.context src false
      let some (aDone,_) := advance a [6] 0 | throw <| IO.userError "close"
      let some (bDone,_) := Container.Channel.advance 7 b [6] 0 | throw <| IO.userError "ref"
      unless aDone.closed && bDone.closed do throw <| IO.userError "empty stream"
      for flag in [false,true] do
        let pairs : List (Running × Container.Live) :=
          [(none,none),(some ⟨a,flag⟩,some ⟨b,flag⟩),(some ⟨aDone,flag⟩,some ⟨bDone,flag⟩)]
        for (x,y) in pairs do
          for codec in [Container.Codec.raw,.keep 3,.br 4,.shared 7 [],.shared 7 [⟨false,.chunk 8⟩]] do
            let new := setup pol 7 {} std {} 20 kind x codec
            let old := Container.connect {} std {} 20 kind y codec
            unless new.map Prod.snd == old.map Prod.snd do throw <| IO.userError "selection"
            tests := tests+1
            if new.isSome then
              accepted := accepted+1
              if let .keep _ := codec then kept := kept+1
    IO.println s!"{kind.code},{tests},{accepted},{tests-accepted},{kept},{tests}"

end Experiments.OEStartStudy
