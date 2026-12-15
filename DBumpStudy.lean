import RCompress.Formats.Container.ActivationArray

open RCompress.Container.Activation RCompress.Container.Activation.Clock
open RCompress.Container.Activation.Clock.Calendar

def main : IO Unit := do
  IO.println "marks,queries,seed,delayed_beyond_end,bases,answers"
  for k in [0,1,8,17,32,64,128,256] do
    for n in [0,1,2,7,16,33,64,128] do
      for seed in [0,1,4] do
        let xs := schedule k n seed
        let bases := samples n
        for b in bases do
          let ans := Cells.prices frame b n xs
          unless ans == Trials.fresh b n xs && ans == run frame 0 n (initial b xs) &&
              ans.length == n do throw <| IO.userError "calendar"
        IO.println s!"{k},{n},{seed},{blocked xs n},{bases.length},{n*bases.length}"
  let huge := uniform 65536
  let answer := Cells.prices frame 0 65536 huge
  unless answer == (List.range 65536).map (fun j => frame (j+1)) do
    throw <| IO.userError "deferred series"
