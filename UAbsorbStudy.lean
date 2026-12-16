import RCompress.Formats.Zstd.Reverse.DeferredCopy

open RCompress Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "level,positive,last,cases,paid,retained,extended,checks"
  for prior in [Prior.zero,.one 4,.two 4 1] do
    for pos in [false,true] do
      for last in [false,true] do
        let mut paid := 0
        let mut matchCount := 0
        let mut added := 0
        let mut checks := 0
        for d in [1:11] do
          for e in [1:11] do
            let x : Deferred.Entry := ⟨prior,d,pos,last⟩
            if !(decide x.Valid) then continue
            let z := x.update e
            match z with
            | .paid _ => paid := paid+1
            | .waiting y =>
              if y == x then matchCount := matchCount+1 else added := added+1
            for a in [1:6] do
              for b in [1:6] do
                for c in [1:6] do
                  for l in [0,5] do
                    let r : Repeats := ⟨a,b,c⟩
                    unless Result.cost r l z == x.pay (Zstd.move r e) 0 do
                      throw <| IO.userError "direction"
                    checks := checks+1
        IO.println s!"{prior.level},{pos},{last},{paid+matchCount+added},{paid},{matchCount},{added},{checks}"
