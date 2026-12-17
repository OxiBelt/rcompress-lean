import RCompress.Algorithms.Reservation.WordDistance

namespace Experiments.NPCountStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "stride,checks,empty,one,multiple,reads,ones"
  for w in [1,2,3,17,31,63,64,65,129,511] do
    let b := (List.range (4096/w+1)).foldl (fun m n => mark m (n*w)) #[]
    let mut tests := 0
    let mut empty := 0
    let mut one := 0
    let mut total := 0
    let mut set := 0
    for start in [0,1,2,31,32,63,64,65,127,128,511,1023,2047] do
      for n in [0,1,2,3,31,63,64,65,127,128,256,511,1024] do
        let (count,probes) := tally b start 0 0 n
        let expected := ((start+n+w-1)/w)-((start+w-1)/w)
        unless count == hits b start n && count == expected && probes == n &&
            Marks.rank b start + count == Marks.rank b (start+n) do throw <| IO.userError "rank"
        tests := tests+1
        total := total+probes
        set := set+count
        if count == 0 then empty := empty+1
        if count == 1 then one := one+1
    IO.println s!"{w},{tests},{empty},{one},{tests-empty-one},{total},{set}"

end Experiments.NPCountStudy
