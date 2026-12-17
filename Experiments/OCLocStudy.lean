import RCompress.Algorithms.Reservation.LoadedAddresses

namespace Experiments.OCLocStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,starts,lookups,atCapacity,sameAfterFull,differentAfterShort"
  for w in [1,2,3,4,5,7,16,31,64,127,256] do
    let mut tests := 0
    let mut oldest := 0
    let mut same := 0
    let mut short := 0
    let payload := (List.range w).map fun i => UInt8.ofNat (133*i+17)
    for c in [0:w] do
      let x : Ring := ⟨Array.replicate w 64,c,0⟩
      let y : Ring := ⟨Array.replicate w 91,c,0⟩
      for i in [0:w] do
        let d := Compact.distance w c i
        unless 0 < d && d ≤ w && Ring.loc w c d == i do throw <| IO.userError "address"
        tests := tests+1
        if d == w then oldest := oldest+1
      unless x.load payload == y.load payload do throw <| IO.userError "full"
      same := same+1
      unless (x.load payload.dropLast).cells != (y.load payload.dropLast).cells do
        throw <| IO.userError "short"
      short := short+1
    IO.println s!"{w},{w},{tests},{oldest},{same},{short}"

end Experiments.OCLocStudy
