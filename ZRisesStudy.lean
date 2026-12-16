import RCompress.Formats.Zstd.Joint.CountEvents

open RCompress Zstd.Joined.Stored Compact Box

def main : IO Unit := do
  IO.println "prefix,pairs,positive_counts,sampled,retained_budget,peak"
  for i in [4,7,8,31,127,384,4096,97537,131072] do
    let k := Kind.sequences
    let mut checked := 0
    let mut samples := 0
    let mut shrink := 0
    let mut peak := 0
    for x in [0,1,125,126,128,32511] do
      let u := k.code (i/3) x
      let points := Compact.Context.copyTrials i u
      peak := max peak points.length
      for y in [0,31,127,32510] do
        let v := k.code (i/3) y
        samples := samples+points.length
        let values := points.map fun q => (q,adjustment k u v q)
        for c in [1:(i-1)/3+1] do
          let price := adjustment k u v c
          let some (d,_) := values.find? (fun (d,z) => d ≤ c && price ≤ z)
            | throw <| IO.userError "cover"
          unless 0 < d && 1+3*d ≤ i do throw <| IO.userError "budget"
          if d < c then shrink := shrink+1
          checked := checked+1
    IO.println s!"{i},24,{checked},{samples},{shrink},{peak}"
