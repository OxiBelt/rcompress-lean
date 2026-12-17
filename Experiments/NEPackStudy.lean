import RCompress.Algorithms.Seeds.BorrowedInitial

namespace Experiments.NEPackStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,history,fixed,compact,omitted,sameState"
  for w in [0,1,3,7,16,256,4096,32768] do
    for n in ([0,1,3,w/4,w/2,w-1,w,w+1,2*w+1] : List Nat).eraseDups do
      let a := Array.replicate n (255 : UInt8)
      let full := direct w a
      let small := compact w a
      unless small.available == full.available && small.base.retained == full.base.retained &&
          ((small == full) == decide (w ≤ n)) do throw <| IO.userError "compact snapshot"
      let f := full.base.cells.size
      let c := small.base.cells.size
      IO.println s!"{w},{n},{f},{c},{f-c},{small == full}"

end Experiments.NEPackStudy
