import RCompress.Algorithms.Seeds.SeedSurface

namespace Experiments.NEFillStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "capacity,occupancies,activeBytes,gapBytes"
  for w in [0,1,2,3,7,8,15,16,31,32,63,64,127,128,255,256] do
    let mut active := 0
    let mut gap := 0
    for size in [0:w+1] do
      let a := ((List.range size).map (fun i => (i*239+67).toUInt8)).toArray
      let r := Seed.padded w a
      unless r == (Ring.create w).load a.toList && r.used == size &&
          r.cells.size == w && r.cursor == (if size < w then size else 0) do
        throw <| IO.userError "physical initialization"
      active := active+size
      gap := gap+(w-size)
    IO.println s!"{w},{w+1},{active},{gap}"

end Experiments.NEFillStudy
