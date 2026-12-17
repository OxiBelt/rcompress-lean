import RCompress.Algorithms.Reservation.SuccessorBit

namespace Experiments.NPNextStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "pattern,marks,searches,found,empty,probes"
  for (k,spots) in [("empty",[]),("start",[0]),("final",[511]),("sparse",[0,127,255,511]),
      ("boundary",[1,63,64,65,127,128,129,190,191,192]),("dense",List.range 512)] do
    let b := spots.foldl mark #[]
    let mut count := 0
    let mut hits := 0
    let mut reads := 0
    for i in [0:513] do
      for fuel in [0,1,2,63,64,65,128,512-i] do
        let (j,c) := seekBit b i 0 fuel
        let expected := spots.find? fun n => i ≤ n && n < i+fuel
        unless j == expected.getD (i+fuel) && c == j-i+(if expected.isSome then 1 else 0) do
          throw <| IO.userError "find"
        if expected.isSome then hits := hits+1
        count := count+1
        reads := reads+c
    IO.println s!"{k},{spots.length},{count},{hits},{count-hits},{reads}"

end Experiments.NPNextStudy
