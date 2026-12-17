import RCompress.Algorithms.Reservation.CompactWork

namespace Experiments.OCBoundStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,n,traceLength,changed,unchanged,distinct,attained"
  for w in [0,1,2,3,5,8,17,31,127,1008] do
    for n in [0,1,w-1,w,w+1,3*w+1,32768] do
      let s := Ring.create w
      let xs : Array UInt8 := Array.replicate n 1
      let out := Compact.load s xs
      let touched := Compact.trace s xs
      let changed := (List.range w).filter fun i => s.cells[i]? != out.cells[i]?
      let distinct := touched.eraseDups.length
      unless touched.length == min n w && distinct == touched.length &&
          changed.length == min n w && changed.all (fun i => touched.contains i) do
        throw <| IO.userError "write bound"
      let equal := Compact.load s (Array.replicate n 0)
      unless equal.cells == s.cells do throw <| IO.userError "non-worst case"
      IO.println s!"{w},{n},{touched.length},{changed.length},{w-changed.length},{distinct},{changed.length == touched.length}"

end Experiments.OCBoundStudy
