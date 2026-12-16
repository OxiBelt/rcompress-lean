import RCompress.Formats.Zstd.Reverse.RepeatInverse

open RCompress Zstd Zstd.Backward

def main : IO Unit := do
  IO.println "mode,requests,queries,accepted,empty,overlap"
  let fields := none :: (List.range 4).map some
  for (m,id) in ([.push,.keep,.swap,.rotate,.previous] : List Move).zipIdx do
    let mut tests := 0
    let mut good := 0
    let mut empty := 0
    let mut same := 0
    let mut inputs := 0
    for d in [:4] do
      for a in fields do
        for b in fields do
          for c in fields do
            let q : Cube := ⟨a,b,c⟩
            let demand := m.pull d q
            if demand.isNone then empty := empty+1
            inputs := inputs+1
            for x in [:5] do
              for y in [:5] do
                for z in [:5] do
                  let r : Repeats := ⟨x,y,z⟩
                  let reverse := decide (accepts demand r)
                  let forward := decide (m.allows d r ∧ q.Holds (m.result d r))
                  unless reverse == forward do throw <| IO.userError "inverse"
                  tests := tests+1
                  if reverse then
                    good := good+1
                    if x == y || y == z || x == z then same := same+1
    IO.println s!"{id},{inputs},{tests},{good},{empty},{same}"
