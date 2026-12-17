import RCompress.Algorithms.Reservation.GrowthInflate

namespace Experiments.NYRawStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "bytes,checks,accepted,failed,emitted,unread"
  let wires : List Bytes := [[],[3,0],[3,0,90,91],[1,0,0,255,255],
      [1,3,0,252,255,65,66,67,17],[1,3,0,251,255,65,66,67],[7,255],[115,4,0],[115,116,4,0]]
  for wire in wires do
    let mut checks := 0
    let mut ok := 0
    let mut total := 0
    let mut tail := 0
    for k in [0,1,2,3,4] do
      let ref := Deflate.readStream .complete 32768 [] k wire
      for read in [0,1,5,16,64] do
        for group in [0,1,2,7] do
          let result := Raw.parse .minimax group .complete read 32768 [] k wire
          unless result == ref do throw <| IO.userError "raw"
          checks := checks+1
          if let some (xs,endAt) := result then
            ok := ok+1
            total := total+xs.length
            tail := tail+endAt.length
    IO.println s!"{wire.length},{checks},{ok},{checks-ok},{total},{tail}"

end Experiments.NYRawStudy
