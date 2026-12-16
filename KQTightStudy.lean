import RCompress.Formats.Zstd.Templates.Schedule.TightHorizon

open RCompress Zstd Templates Templates.Schedule Adverse

def main : IO Unit := do
  IO.println "horizon,cuts,input,globalWire,bufferedWire,regret"
  for n in [1,2,3,5,8,16] do
    for k in [0,1,2,4,7] do
      let chunks := input (n-1) (k+1)
      let xs := chunks.flatten
      let raw := buffered n 38 xs
      let full := Schedule.encode 38 xs
      unless pieces 38 xs == chunks && raw.length == full.length+14*k &&
          readSeriesFast (Group.profile .rfc) xs.length raw == some xs &&
          readSeriesFast (Group.profile .inclusive) xs.length full == some xs do
        throw <| IO.userError "witness"
      IO.println s!"{n},{k},{xs.length},{full.length},{raw.length},{raw.length-full.length}"
