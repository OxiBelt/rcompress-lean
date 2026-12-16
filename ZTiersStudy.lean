import RCompress.Formats.Zstd.Joint.HeaderEnvelope

open RCompress Zstd Zstd.Joined Stored Gap

def main : IO Unit := do
  IO.println "from,through,lengths,allowance,old_larger,attaining_literals,attaining_sequences"
  for (lo,hi) in [(9,38),(39,415),(416,4479),(4480,101631),(101632,131072)] do
    let mut wins := 0
    let goal := penalty lo
    for n in [lo:hi+1] do
      let mut highest := 0
      for l in [2,32,4096] do
        for c in [1,128,32512] do
          if l+3*c ≤ n && l+7 ≤ n then
            highest := max highest (Quotient.literalHeader l+Quotient.amount c-2)
      unless highest == goal && highest == penalty n && highest ≤ BitPath.overhead n do
        throw <| IO.userError "envelope"
      if highest < BitPath.overhead n then wins := wins+1
    let (l,c) := trial lo
    IO.println s!"{lo},{hi},{hi+1-lo},{goal},{wins},{l},{c}"
