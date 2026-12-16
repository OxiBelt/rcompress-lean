import RCompress.Formats.Brotli.Reference.OrdinaryEnvelope

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "budget,largest,formula,achieving,postfix,direct"
  for k in [6:38] do
    let mut high := 0
    let mut winners := 0
    let mut post := 0
    let mut direct := 0
    for c in configs do
      let p := params false c
      for i in [:p.alphabet] do
        if field false c+p.bits i > k then continue
        let d := p.resolve {} i (2^p.bits i-1)
        if high < d then
          high := d
          winners := 0
          post := c.1.val
          direct := p.direct
        if high == d then winners := winners+1
    unless high == regular k do throw <| IO.userError s!"budget {k}"
    IO.println s!"{k},{high},{regular k},{winners},{post},{direct}"
