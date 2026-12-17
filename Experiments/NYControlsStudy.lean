import RCompress.Algorithms.Reservation.GrowthVectors

namespace Experiments.NYControlsStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "length,btype,raw,gzip,zlib,strategies,checks,decoded,refused,streamTail"
  let license := (← IO.FS.readBinFile "LICENSE").data.toList
  for v in Reference.cases do
    let raw := Reference.raw v
    let xs := license.take v.size
    let kind := ((raw.headD 0).toNat/2)%4
    let mut decoded := 0
    let mut refused := 0
    let mut tail := 0
    for s in [Strategy.terminal,.minimax,.powers] do
      for batch in [0,7,256] do
        let cap := xs.length
        let run := Raw.inflate s batch 8
        let member := Members.decode s batch 8
        let wrapped := Wrapped.decode s batch 8 none
        unless run cap raw == some xs && member cap v.gz == some xs &&
            wrapped cap v.zz == some xs do throw <| IO.userError "cross-check"
        decoded := decoded+3
        if cap > 0 then
          unless (run (cap-1) raw).isNone && (member (cap-1) v.gz).isNone &&
              (wrapped (cap-1) v.zz).isNone do throw <| IO.userError "size"
          refused := refused+3
        unless (run cap raw.dropLast).isNone && (member cap v.gz.dropLast).isNone &&
            (wrapped cap v.zz.dropLast).isNone do throw <| IO.userError "truncation"
        refused := refused+3
        let rest : Bytes := [65,66,0]
        unless Raw.parse s batch .canonical 16 32768 [] cap (raw++rest) == some (xs,rest) &&
            Members.read s batch 16 cap (v.gz++rest) == some (xs,rest) &&
            Wrapped.read s batch 16 none cap (v.zz++rest) == some (xs,rest) do
          throw <| IO.userError "suffix"
        tail := tail+3
    IO.println s!"{v.size},{kind},{raw.length},{v.gz.length},{v.zz.length},3,{decoded+refused+tail},{decoded},{refused},{tail}"

end Experiments.NYControlsStudy
