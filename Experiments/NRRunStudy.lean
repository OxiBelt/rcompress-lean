import RCompress.Algorithms.Reservation.MergedSlices

namespace Experiments.NRRunStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "stride,queries,scalarBits,counts,loads,emptyIntervals,matchingBits"
  for d in [1,2,3,5,17,31,63,64,65,71,128,257] do
    let b := (List.range (16384/d+1)).foldl (fun x i => mark x (i*d)) #[]
    let mut tests := 0
    let mut bits := 0
    let mut ops := 0
    let mut words := 0
    let mut emptyCount := 0
    let mut high := 0
    for v in [0,1,2,31,64,65,127,128,511,512,1023,1024,4095,4096,8191,16384] do
      for n in [0,1,3,7,31,63,64,65,93,127,v/2,v] do
        if n > v then continue
        let hold := Wide.begin b v
        let (a,t) := Wide.count b v n hold
        unless a == hits b (v-n) n && t.counts == Wide.blocks v n &&
            t.loads+(v-n)/64 == (v+63)/64 do throw <| IO.userError "complete"
        ops := ops+t.counts
        bits := bits+n
        words := words+t.loads
        high := high+a
        if n == 0 then emptyCount := emptyCount+1
        tests := tests+1
    IO.println s!"{d},{tests},{bits},{ops},{words},{emptyCount},{high}"

end Experiments.NRRunStudy
