import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.ZeroRisk

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "origin,states,settings,correct,atTie,afterGap"
  for a in List.finRange 241 do
    let mut tests := 0
    let mut tied := 0
    let mut gaps := 0
    for s in [none,some a] do
      for xs in [[spike a],[Nested.raw,spike a],[spike a,Nested.raw],[spike a,Nested.raw,spike a]] do
        for b in [0,3,6] do
          let js := jobs xs
          let q := withLimit s js b
          unless q.cost == value s js && q.risk == 0 && exitState s q.marks == some a do
            throw <| IO.userError "safe"
          if q.cost == baseline js then tied := tied+1
          if xs.length > 1 then gaps := gaps+1
          tests := tests+1
    IO.println s!"{a.val},2,3,{tests},{tied},{gaps}"
