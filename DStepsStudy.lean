import RCompress.Formats.Container.ActivationWork

open RCompress.Container.Activation RCompress.Container.Activation.Clock RCompress.Container.Activation.Clock.Meter

def main : IO Unit := do
  IO.println "family,events,queries,tests,naive_tests,update_attempts,bound"
  for k in [0,1,4,15,31,63,127,255,511,1023] do
    for n in [0,1,2,16,128,1024] do
      for (label,xs) in paths k n do
        let cost := Cells.ChargeCount.all frame 0 n (Cells.start 0 n xs)
        let count := repeated xs n
        let upper := xs.length+n-1
        unless cost.probes ≤ upper && cost.deferred ≤ xs.length do
          throw <| IO.userError "bound"
        if label == "tests" && n > 0 then
          unless cost.probes == upper && count == xs.length*n do
            throw <| IO.userError "tests"
        if label == "writes" && n > 1 && cost.deferred != xs.length then
          throw <| IO.userError "calendar"
        IO.println s!"{label},{xs.length},{n},{cost.probes},{count},{cost.deferred},{upper}"
