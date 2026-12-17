import RCompress.Algorithms.Seeds.ReachEngine

namespace Experiments.NEModeStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,source,local,legal,submitted,skippedByPhysicalOnly"
  for w in [1,2,4,8,16,32] do
    for m in [0,1,w/2,w,w+1] do
      for n in [0,1,3,7,w] do
        let a := (List.range m).toArray.map (fun i => (3*i+5).toUInt8)
        let x := (List.range n).map (fun i => (7*i+19).toUInt8)
        let s := (compact w a).append x
        let t := (direct w a).append x
        let top := min w s.available
        let mut skipped := 0
        for d in [1:top+1] do
          for k in [1,3,7,35] do
            let reference := s.copy d k
            if physicalOnly.run s d k != reference then skipped := skipped+1
            unless physicalOnly.run t d k == t.copy d k &&
                reference.out == (t.copy d k).out &&
                (Tape.vectorEngine 4).run s d k == reference do
              throw <| IO.userError "engine contract"
        unless skipped == (top - s.base.cells.size) * 4 do throw <| IO.userError "separation"
        IO.println s!"{w},{m},{n},{top},{top*4},{skipped}"

end Experiments.NEModeStudy
