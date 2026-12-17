import RCompress.Algorithms.Seeds.BorrowedPackets

namespace Experiments.NEStreamStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,credit,replays,successes,invalid,limited"
  let ts := [Token.lit 97,Token.copy 1 3,Token.copy 3 7,
    Token.lit 98,Token.copy 9 5,Token.copy 2 6]
  for w in [0,1,2,3,8,9,16] do
    for k in [0,11,17,22,23,24,99] do
      let p := Limits.mk w 3 258
      let mut ok := 0
      let mut bad := 0
      let mut limit := 0
      for n in [0,1,7,19] do
        let a := Array.replicate n (13 : UInt8)
        let spec := feed p (start p a.toList k) ts
        for i in [0:ts.length+1] do
          for j in [i:ts.length+1] do
            let chunks := [ts.take i, (ts.drop i).take (j-i),ts.drop j]
            for e in [Tape.splitEngine,Tape.serialEngine,Tape.vectorEngine 4] do
              let actual := segments e p (compact w a).base k chunks
              match Seed.view actual,spec with
              | .ok x,.ok y =>
                unless x == y do throw <| IO.userError "boundary state"
                ok := ok+1
              | .error .invalid,.error .invalid => bad := bad+1
              | .error .outputLimit,.error .outputLimit => limit := limit+1
              | _,_ => throw <| IO.userError "packet error"
      IO.println s!"{w},{k},{ok+bad+limit},{ok},{bad},{limit}"

end Experiments.NEStreamStudy
