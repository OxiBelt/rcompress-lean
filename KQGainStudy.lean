import RCompress.Formats.Zstd.Templates.Schedule.ActivationCost

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "window,ceiling,max_relative,attaining_gain"
  for a in List.finRange 241 do
    let cap := credit (some a)
    let mut maxSeen := 0
    let mut atGain := 0
    for g in [:129] do
      let plain := g-cap
      let localPrice := g
      let delta := localPrice-plain
      unless delta ≤ cap && delta < 16 do throw <| IO.userError "price"
      if delta > maxSeen then
        maxSeen := delta
        atGain := g
    unless maxSeen == cap do throw <| IO.userError "capacity"
    IO.println s!"{a.val},{cap},{maxSeen},{atGain}"
