import RCompress.Formats.Zstd.Templates.Schedule.Robust.ConflictingExits
import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitMinimum

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "depth,states,prices,minimum,maximum,free,fullFee"
  let pairs : List State := [none,some 0,some 50,some 238,some 239,some 240]
  for n in [:7] do
    let js := jobs (Nested.source.take n)
    for s in pairs do
      let best := value s js
      let mut hi := 0
      let mut freeCount := 0
      let mut fullFee := 0
      for t in pairs do
        let amount := terminal s js t
        let all := costs s (js++[gate t])
        unless best ≤ amount && amount ≤ best+credit t &&
            all.min? == some (amount+offset t) do throw <| IO.userError "terminal"
        hi := max hi amount
        if amount == best then freeCount := freeCount+1
        if amount == best+credit t then fullFee := fullFee+1
      IO.println s!"{n},{(s.map Fin.val).getD 241},{pairs.length},{best},{hi},{freeCount},{fullFee}"
