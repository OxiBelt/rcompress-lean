import RCompress.Formats.Zstd.Templates.Schedule.FixedJobs

open RCompress Zstd Huffman Templates.Schedule

def main : IO Unit := do
  IO.println "origin,price,initial,same,alternative"
  for a in List.finRange 241 do
    let b := if a.val = 0 then 1 else (0 : Origin)
    unless charge none a == Reduction.bound a && charge (some a) a == 0 &&
        charge (some b) a == Reduction.bound a do throw <| IO.userError "activation"
    IO.println s!"{a.val},{Reduction.bound a},{charge none a},{charge (some a) a},{charge (some b) a}"
