import RCompress.Algorithms.Reservation.RetireBank

namespace Experiments.OAEndStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "window,prior,states,unchanged,oldHeld,oldStaged,after,stepsBlocked"
  for w in [2,31,1008,32752,2^30-16] do
    for n in [0,1,3,7,31,127,1024,65536] do
      let mut states := 0
      let mut kept := 0
      let mut cells := 0
      let mut pending := 0
      let mut after := 0
      let mut blocked := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        let a := Buffer.Batch.push (Buffer.create (pol.plan w)) (Array.replicate n 77)
        for k in [0,1,17,128] do
          let b : Bank := ⟨⟨a.ring,Array.replicate k 42⟩,n,{}⟩
          let z := retired b.size
          unless z.size == n+k && z.tape.out.isEmpty && z.tape.base.cells.isEmpty &&
              z.delivered == b.size do throw <| IO.userError "terminal"
          states := states+1
          cells := cells+b.tape.base.cells.size
          pending := pending+k
          after := after+z.tape.base.cells.size
          if z.size == b.size then kept := kept+1
          for tail in [[],[true],[false],List.replicate 7 false,List.replicate 8 false,
              List.replicate 33 true] do
            unless (Rolling.read (.done b w) tail).isNone && (Rolling.read (.done z w) tail).isNone do
              throw <| IO.userError "unexpected read"
            blocked := blocked+1
      IO.println s!"{w},{n},{states},{kept},{cells},{pending},{after},{blocked}"

end Experiments.OAEndStudy
