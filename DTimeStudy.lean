import RCompress.Formats.Container.ActivationClock

open RCompress.Container.Activation RCompress.Container.Activation.Clock
open RCompress.Container.Activation.Clock.Trials

def main : IO Unit := do
  unless run frame 0 3 (initial 1 delayCase) == [2,2,4] &&
      run frame 0 3 (initial 1 (immediate delayCase)) == [4,4,4] do
    throw <| IO.userError "premature charge"
  IO.println "base,marks,lists,queries,premature_charge_differs"
  for b in [1,125,127,16382] do
    for k in [0:5] do
      let mut all := 0
      let mut early := 0
      for xs in grid b k do
        let sorted := order xs
        let out := run frame 0 5 (initial b sorted)
        unless out == fresh b 5 xs do throw <| IO.userError "reuse"
        if out != run frame 0 5 (initial b (immediate sorted)) then
          early := early+1
        all := all+1
      IO.println s!"{b},{k},{all},{5*all},{early}"
