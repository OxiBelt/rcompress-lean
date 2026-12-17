import RCompress.Formats.Zlib.Preset.ProbeLower

namespace Experiments.NACostStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "distance,lengths,shortestBits,largestBits,cheapestCount,probeBytes"
  for d in [1,2,3,4,5,15,16,17,31,32,33,255,256,257,1024,4095,4096,4097,8192,16384,32768] do
    let mut best := 100
    let mut worst := 0
    let mut ties := 0
    let lower := Deflate.fixedPrice (.copy d 3)+10
    for n in [3:259] do
      let ts := [Token.copy d n]
      let bits := (Deflate.fixedBlock true ts).length
      let actual := (Deflate.serializeFixed ts).length
      unless lower ≤ bits && bits == Preset.fields ts+10 && d ≤ Preset.radius actual do
        throw <| IO.userError "reach"
      best := min best bits
      worst := max worst bits
      if bits == lower then ties := ties+1
    unless best == lower do throw <| IO.userError "attainment"
    IO.println s!"{d},{256},{best},{worst},{ties},{(Preset.probe (d-1)).length}"

end Experiments.NACostStudy
