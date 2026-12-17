import RCompress.Formats.Container.Rolling.OutputInterval

namespace Experiments.OEIntervalStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,checks,beyond,overlap,empty,reported,queued"
  for n in [0,1,2,3,7,11] do
    let xs := (List.range n).map fun i => UInt8.ofNat (17*i+11)
    let mut casesCount := 0
    let mut ahead := 0
    let mut both := 0
    let mut empty := 0
    let mut output := 0
    let mut rest := 0
    for sent in [0:n+3] do
      for a in [0:n+1] do
        for b in [a:n+1] do
          for k in [0:n+3] do
            let high := max b (sent+k)
            let extra := portion xs (max sent a) high
            let found := portion xs sent a ++ extra
            unless found == portion xs sent high && found.take k == (xs.drop sent).take k &&
                found.drop k == portion xs (sent+k) b && extra.length == min high n-max sent a do
              throw <| IO.userError "interval"
            if sent > n then ahead := ahead+1
            if sent < a && a < min b (sent+k) then both := both+1
            if extra.isEmpty then empty := empty+1
            output := output+(found.take k).length
            rest := rest+(found.drop k).length
            casesCount := casesCount+1
    IO.println s!"{n},{casesCount},{ahead},{both},{empty},{output},{rest}"

end Experiments.OEIntervalStudy
