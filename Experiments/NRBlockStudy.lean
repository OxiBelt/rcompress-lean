import RCompress.Algorithms.Reservation.CarryWord

namespace Experiments.NRBlockStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "upper,step,intervals,fetches,wordLoads,liveBoundaries"
  let bits : Words := (Array.range 1024).map fun i => UInt64.ofNat (i*137+17)
  for x in [0,1,63,64,65,129,257,4095,8192,32768] do
    for gap in [1,2,3,31,63,64,65,70,127,257] do
      let mut high := x
      let mut hold := Wide.begin bits high
      let mut batches := 0
      let mut shared := 0
      for _ in [0:x] do
        if high == 0 then break
        let mut n := min gap high
        for _ in [0:n] do
          if n == 0 then break
          let k := Wide.width high n
          hold := fetch bits high hold
          unless hold.hot == Marks.word bits ((high-1)/64) do throw <| IO.userError "wrong word"
          high := high-k
          n := n-k
          if high%64 != 0 then
            unless hold.hot == Marks.word bits (high/64) do throw <| IO.userError "stale word"
            shared := shared+1
        batches := batches+1
      unless high == 0 && hold.loads == (x+63)/64 do throw <| IO.userError "read count"
      IO.println s!"{x},{gap},{batches},{hold.counts},{hold.loads},{shared}"

end Experiments.NRBlockStudy
