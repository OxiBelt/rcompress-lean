import RCompress.Formats.Zstd.Reverse.DeferredCount

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "cap,patterns,space,holes,bits,entries_enumerated"
  for d in List.range 11 ++ [15,31,63,127,255,1023,2047,4095,8191,16383,32767,65535,131053,131071] do
    let n := Catalog.count d
    let size := space d
    let enumerated := if d ≤ 10 then (Catalog.all (LZ.through d)).length else 0
    unless n ≤ size && (d > 10 || n == enumerated) do throw <| IO.userError "count"
    IO.println s!"{d},{n},{size},{size-n},{if n == 1 then 0 else (n-1).log2+1},{enumerated}"
