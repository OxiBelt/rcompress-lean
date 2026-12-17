import RCompress.Algorithms.Seeds.BorrowedIssue

namespace Experiments.NEIssueStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,minCopy,maxCopy,attempts,accepted,rejected"
  for w in [0,1,2,4,8,16] do
    for (lo,hi) in [(0,0),(0,3),(2,1),(3,7),(3,258)] do
      let p := Limits.mk w lo hi
      let mut tries := 0
      let mut success := 0
      for n in [0,1,3,7,16] do
        let a := (List.range n).toArray.map (fun i => (i+20).toUInt8)
        let x := [90,70,20].take (n%4)
        let s := (compact w a).append x
        let h := a.toList ++ x
        let tests := [Token.lit 255] ++ (List.range (w+3)).flatMap fun d =>
          [0,1,2,3,4,7,8,258,259].map (Token.copy d)
        for t in tests do
          let expected := (step? p h t).map s.append
          for e in [Tape.serialEngine,Tape.splitEngine,Tape.vectorEngine 0,Tape.vectorEngine 5] do
            let z := Tape.issue e p s t
            unless z == expected do throw <| IO.userError "issue"
            tries := tries+1
            if z.isSome then success := success+1
      IO.println s!"{w},{lo},{hi},{tries},{success},{tries-success}"

end Experiments.NEIssueStudy
