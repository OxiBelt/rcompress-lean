import RCompress.Algorithms.Reservation.LoadedCells

namespace Experiments.OCCountStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,checks,normalized,validUsed,ignoredCount"
  for w in [0,1,2,3,4,7,16,31,127] do
    let mut n := 0
    let mut proper := 0
    let mut inner := 0
    let mut independent := 0
    for i in [0,w/2,w-1,w,w+5] do
      for u in [0,1,w/2,w,w+1,2^20] do
        let old : Ring := ⟨Array.replicate w 115,i,u⟩
        for k in [0,1,w-1,w,w+1,2*w+3] do
          let xs := (List.range k).map fun j => UInt8.ofNat (29*j+17)
          let out := old.load xs
          let flat := Ring.load {old with used := 0} xs
          unless out.cells.size == w && out.cells == flat.cells && out.cursor == flat.cursor do
            throw <| IO.userError "occupancy"
          independent := independent+1
          if k > 0 then
            unless out.cursor < max 1 w && out.used ≤ w do throw <| IO.userError "bounds"
            proper := proper+1
          if u ≤ w then
            unless out.used == min w (u+k) do throw <| IO.userError "used"
            inner := inner+1
          n := n+1
    IO.println s!"{w},{n},{proper},{inner},{independent}"

end Experiments.OCCountStudy
