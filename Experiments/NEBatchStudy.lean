import RCompress.Algorithms.Seeds.BorrowedResult

namespace Experiments.NEBatchStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,prior,local,copyCount,left,output,base,total,liveByteCeiling"
  for w in [1,2,4,8,64,32768] do
    for n in [0,1,3,7,w-1,w,w+1] do
      let a := (List.range n).toArray.map (fun i => (i*91+23).toUInt8)
      for b in [1,4,9] do
        let s := (compact w a).append (List.replicate b 101)
        for count in [0,1,3,16] do
          let ts := List.replicate count (Token.copy 1 258)
          let k := 5000
          let p := Limits.mk w 3 258
          let .ok (u,left) := Tape.run Tape.splitEngine p s k ts
            | throw <| IO.userError "batch rejected"
          let size := u.base.cells.size + u.out.size
          let ceiling := min w n + b + min k (count*258)
          unless size == ceiling && left+u.out.size == b+k && u.base == s.base do
            throw <| IO.userError "occupancy"
          IO.println s!"{w},{n},{b},{count},{left},{u.out.size},{u.base.cells.size},{size},{ceiling}"

end Experiments.NEBatchStudy
