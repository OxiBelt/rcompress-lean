import RCompress.Algorithms.Checkpoint.CheckpointEnvelope

namespace Experiments.NFStopStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,pattern,probe,insert,increment,cases,wins,ties,losses,baseline,selected"
  for w in [8,64,256] do
    for mode in ["literal","near","far","late","mixed"] do
      for (probe,add,extra) in [(1,0,0),(1,0,1),(1,1,1),(1,4,1),(4,1,1),(2,2,4)] do
        let mut wins := 0
        let mut ties := 0
        let mut losses := 0
        let mut baseline := 0
        let mut selected := 0
        for m in [1,3,8,16,64] do
          for count in [1,2,7,16,64,256] do
            let ts := (List.range count).map fun i =>
              match mode with
              | "literal" => Token.lit 0
              | "near" => Token.copy 2 m
              | "far" => Token.copy w m
              | "late" => if i+1 == count then Token.copy w m else Token.lit 0
              | _ => if i%3 == 0 then Token.copy (w/2) m else Token.copy 1 3
            let b := Credit.bill ts
            for r in [0,w/4,w/2,w-1,w] do
              let before := price probe add (Credit.effort w ts 0)
              let after := extra*ts.length + price probe add (charge b ts (live w r ts))
              let saved := price probe add (savedWork w w r ts)
              unless before+extra*ts.length == after+saved do throw <| IO.userError "account"
              baseline := baseline+before
              selected := selected+after
              if after < before then wins := wins+1
              else if after == before then ties := ties+1
              else losses := losses+1
        unless add != 0 || extra < probe || wins == 0 do throw <| IO.userError "cold win"
        IO.println s!"{w},{mode},{probe},{add},{extra},{wins+ties+losses},{wins},{ties},{losses},{baseline},{selected}"

end Experiments.NFStopStudy
