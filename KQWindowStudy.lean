import RCompress.Formats.Zstd.Templates.Schedule.ActiveOrigins

open RCompress Zstd Zstd.Huffman Zstd.Templates.Schedule

def main : IO Unit := do
  IO.println "spread,inputs,eligible,origins,largest"
  let all := List.finRange 241
  for gap in [:256] do
    let mut eligible := 0
    let mut total := 0
    let mut largest := 0
    for i in [:256-gap] do
      let xs := [UInt8.ofNat i,UInt8.ofNat (i+gap)]
      let choices := origins xs
      let explicit := all.filter (fun a => xs.all (fun x => decide (Pairs.Inside a x)))
      unless choices == explicit && choices.length ≤ 16 do throw <| IO.userError "bounds"
      if !choices.isEmpty then eligible := eligible+1
      total := total+choices.length
      largest := max largest choices.length
    IO.println s!"{gap},{256-gap},{eligible},{total},{largest}"
