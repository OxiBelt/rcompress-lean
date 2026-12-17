import RCompress.Algorithms.Reservation.GrowthWriter

namespace Experiments.NYWriterStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "n,plan,inputBytes,wireBytes,limitChecks,valid,invalid,extraRejected"
  for n in [0,1,2,7,15,31,64,127,258] do
    let data := (List.range n).map (fun i => UInt8.ofNat (i%7+11))
    let ts := data.map Token.lit
    for (label,wire) in [("stored",Deflate.store data),("fixed",Deflate.serializeFixed ts),
        ("dense",Wire.pack (Deflate.denseBlock true ts)),("selected",Deflate.select data ts)] do
      let mut good := 0
      let mut bad := 0
      let mut trailing := 0
      for s in [Strategy.terminal,.minimax,.powers] do
        for batch in [1,7,1024] do
          unless Raw.inflate s batch 8 n wire == some data do throw <| IO.userError "wire"
          good := good+1
          if n > 0 then
            unless (Raw.inflate s batch 8 (n-1) wire).isNone do throw <| IO.userError "credit"
            bad := bad+1
          unless (Raw.inflate s batch 8 n (wire++[0])).isNone do throw <| IO.userError "tail"
          trailing := trailing+1
      IO.println s!"{n},{label},{data.length},{wire.length},{good+bad},{good},{bad},{trailing}"

end Experiments.NYWriterStudy
