import RCompress.Formats.Brotli.Reference.CapacityGap

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "depth,fullCapacity,nonMaxCount,maxNonFull,minLoss"
  for b in [:16] do
    let mut low := 0
    let mut count := 0
    let w := if b == 0 then 0 else 2^b
    for t in [:256] do
      let m := w*t
      if m == fullCapacity then continue
      unless m ≤ almost do throw <| IO.userError "gap"
      low := max low m
      count := count+1
    IO.println s!"{b},{w*255},{count},{low},{fullCapacity-low}"
