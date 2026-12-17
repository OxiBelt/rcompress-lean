import RCompress.Algorithms.Reservation.MarkChanges

namespace Experiments.NPBitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "spacing,sets,duplicates,highest,words,checkedBits"
  for stride in [1,2,3,7,31,32,63,64,65,127,491] do
    let positions := [0,63,64,127,128,191,192] ++
      (List.range 65).map (fun j => j*stride) ++ [0,1,63,64,127,511,4095]
    let mut words : Marks.Words := #[]
    let mut high := 0
    let mut seen := []
    let mut dup := 0
    let mut checks := 0
    for k in positions do
      if seen.contains k then dup := dup+1
      seen := k::seen
      high := max high k
      words := Marks.mark words k
      unless words.size == high/64+1 do throw <| IO.userError "size"
      for i in [k-1,k,k+1,0,1,63,64,127,128,high,high+1] do
        unless marked words i == seen.contains i do throw <| IO.userError "bit"
        checks := checks+1
    for i in [0:high+65] do
      unless marked words i == seen.contains i do throw <| IO.userError "image"
      checks := checks+1
    IO.println s!"{stride},{positions.length},{dup},{high},{words.size},{checks}"

end Experiments.NPBitStudy
