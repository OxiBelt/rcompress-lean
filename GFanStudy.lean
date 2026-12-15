import RCompress.Formats.Gzip.ValidationTradeoff

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

def main : IO Unit := do
  IO.println "bytes,low,jumps,probes,saved_cases,ties,losses,peak_penalty,last_mismatch"
  for k in [:252] do
    let l := UInt8.ofNat k
    let a := (bytes (Fan.layout l 0)).toArray
    let p := Fan.plan l
    let mut best := 0
    let mut same := 0
    let mut losses := 0
    let mut peak := 0
    for h in [:256] do
      let now := a.set! 3 (UInt8.ofNat h)
      let fast := play now p 0
      let reference := reads now 0 a.size
      unless fast == (true,767) && reference == 3*(256-h) &&
          Check.region now 0 now.size do throw <| IO.userError "alternative"
      if fast.2 < reference then best := best+1
      if fast.2 == reference then same := same+1
      if fast.2 > reference then losses := losses+1
      peak := max peak (fast.2-reference)
    let different := (a.set! 3 255).set! (a.size-253) 255
    let other := play different p 0
    unless other.1 && Check.region different 0 a.size && other.2 > 767 do
      throw <| IO.userError "late mismatch"
    IO.println s!"{a.size},{l.toNat},256,767,{best},{same},{losses},{peak},{other.2}"
