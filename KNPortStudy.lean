import RCompress.Formats.Deflate.Coupled.WindowPortfolio

open RCompress Deflate.Coupled.Nibble

def label : Program → String
  | .stored => "stored"
  | .fixedOnly => "fixed"
  | .packed _ => "paired"

def main : IO Unit := do
  IO.println "origin,span,length,tie,program,bytes,estimated"
  for n in [0,1,8,15,16,18,19,22,23,24,25,48,128] do
    for origin in [0,48,136,143,160,220] do
      for span in [1,14,15,16,32] do
        let xs := (List.range n).map (fun i => UInt8.ofNat (origin+(i%span)))
        let summary := measure xs
        for tie in [false,true] do
          let plan := dispatch xs tie
          let v := plan.writes xs
          unless v.length == plan.price summary && strict .two n v == some xs do
            throw <| IO.userError "route"
          IO.println s!"{origin},{span},{n},{tie},{label plan},{v.length},{plan.price summary}"
