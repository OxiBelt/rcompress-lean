import RCompress.Algorithms.Seeds.BorrowedRun

namespace Experiments.NERunStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,credit,cases,successful,invalid,limited"
  let tokens := [Token.lit 64,Token.copy 0 1,Token.copy 0 3,Token.copy 1 3,
    Token.copy 2 3,Token.copy 3 3,Token.copy 4 8,Token.copy 9 2,Token.copy 9 7]
  for w in [0,1,2,4,8,9] do
    for k in [0,1,2,3,4,7,9,17] do
      let p := Limits.mk w 3 7
      let mut ok := 0
      let mut bad := 0
      let mut limit := 0
      for size in [0,1,3,10] do
        let a := Array.replicate size (99 : UInt8)
        let s := compact w a
        for t in tokens do
          for u in tokens do
            let ts := [t,u,Token.lit 91]
            let spec := Tape.project s (feed p (start p a.toList k) ts)
            for e in [Tape.splitEngine,Tape.serialEngine,Tape.vectorEngine 4] do
              match Tape.run e p s k ts,spec with
              | .ok x,.ok y =>
                unless x == y do throw <| IO.userError "accepted state"
                ok := ok+1
              | .error .invalid,.error .invalid => bad := bad+1
              | .error .outputLimit,.error .outputLimit => limit := limit+1
              | _,_ => throw <| IO.userError "first failure"
      IO.println s!"{w},{k},{ok+bad+limit},{ok},{bad},{limit}"

end Experiments.NERunStudy
