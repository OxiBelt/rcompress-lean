import RCompress.Algorithms.Reservation.MaskedCounts

namespace Experiments.NRMaskStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "pattern,word,checks,empty,ones,fullWidth"
  for (name,n) in [("empty",0),("low",1),("high",2^63),("ones",2^64-1),
      ("alternating",(2^64-1)/3),("third",(2^63-1)/7),("mixed",0xb37c1037ac5fb983)] do
    let x := UInt64.ofNat n
    let b := #[x,x,x]
    let mut checked := 0
    let mut zeros := 0
    let mut total := 0
    for start in [0:65] do
      for len in [0:65-start] do
        let value := segment x start len
        unless value == hits b (64+start) len && value ≤ len do
          throw <| IO.userError "lanes"
        checked := checked+1
        if value == 0 then zeros := zeros+1
        total := total+value
    IO.println s!"{name},{x},{checked},{zeros},{total},{segment x 0 64}"

end Experiments.NRMaskStudy
