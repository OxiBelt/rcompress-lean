import RCompress.Algorithms.Reservation.SafeInversion

namespace Experiments.NOSafeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "unit,profiles,feasible,direct,needCheck,throughTwo,safePaths"
  for d in [1,2,3,4,5,8,16] do
    if pos : 0 < d then
      let mut n := 0
      let mut count := 0
      let mut direct := 0
      let mut low := 0
      let mut paths := 0
      for h in [d:4*d+1] do
        for b in [2*d:5*d+1] do
          for r in [4*d-1,4*d,4*d+1,5*d,6*d,9*d] do
            n := n+1
            let uniform := decide (Joint.Feasible h b r d)
            let safe := decide (Inverse.Safe h b r d)
            if uniform then count := count+1
            if Inverse.factor h b d ≤ 2*d then
              unless uniform == safe do throw <| IO.userError "low classification"
              if uniform then low := low+1
            if safe then
              unless uniform do throw <| IO.userError "false positive"
              direct := direct+1
              for v in [0,1,2,31,128,32768] do
                let xs := Inverse.path h b d v
                unless accepts (ratio h b r d pos) xs && xs.length ≤ Joint.depth (Inverse.factor h b d) d v do
                  throw <| IO.userError "uncertified"
                paths := paths+1
      IO.println s!"{d},{n},{count},{direct},{count-direct},{low},{paths}"

end Experiments.NOSafeStudy
