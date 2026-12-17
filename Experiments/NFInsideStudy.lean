import RCompress.Algorithms.Checkpoint.RelativeBudget

namespace Experiments.NFInsideStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,futureReach,work0,workK,trials,insert0,insertK,strictScans,strictInserts"
  for w in [1,2,4,8,16,32,64,128] do
    for r in ([0,1,w/2,w-1,w] : List Nat).eraseDups do
      let mut work0 := 0
      let mut workK := 0
      let mut insert0 := 0
      let mut insertK := 0
      let mut trials := 0
      let mut strictScans := 0
      let mut strictInserts := 0
      for d in [1:w+1] do
        for m in [1,2,3,5,7,16,31] do
          for count in [0,1,2,3,7,15] do
            let ts := List.replicate count (Token.copy d m)
            let k := live w r ts
            let base := Credit.effort w ts 0
            let new := Credit.effort w ts k
            unless new.1 ≤ base.1 && new.2 ≤ base.2 && new.2+k ≤ w &&
                new.1 ≤ min count (w-k) do throw <| IO.userError "displacement budget"
            work0 := work0+base.1
            workK := workK+new.1
            insert0 := insert0+base.2
            insertK := insertK+new.2
            trials := trials+1
            if new.1 < base.1 then strictScans := strictScans+1
            if new.2 < base.2 then strictInserts := strictInserts+1
      IO.println s!"{w},{r},{work0},{workK},{trials},{insert0},{insertK},{strictScans},{strictInserts}"

end Experiments.NFInsideStudy
