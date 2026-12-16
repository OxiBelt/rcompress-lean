import RCompress.Formats.Zstd.Templates.Schedule.Robust.EliminateLoss

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "horizon,cuts,bytes,local,neutral,full,fullBudget,improvement"
  for h in [0,1,2,3,7,15] do
    for k in [0,1,2,3,7,11] do
      let xs := (Adverse.input h (k+1)).flatten
      let localWire := buffered (h+1) 38 xs
      let safe := Robust.encode 0 (h+1) 38 xs
      let risk := Robust.encode 6 (h+1) 38 xs
      let exact := Schedule.encode 38 xs
      unless safe.length == exact.length && localWire.length == safe.length+14*k &&
          risk.length == exact.length && readSeriesFast (Group.profile .rfc) xs.length safe == some xs do
        throw <| IO.userError "tie"
      IO.println s!"{h+1},{k},{xs.length},{localWire.length},{safe.length},{exact.length},{risk.length},{localWire.length-safe.length}"
