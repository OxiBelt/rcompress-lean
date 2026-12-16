import RCompress.Formats.Brotli.Reference.WideEnvelope

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "budget,actual,ceiling,ties,firstPost,firstDirect,unreachable"
  let bounds := configs.flatMap fun c =>
    let p := params true c
    (List.range p.alphabet).filterMap fun i =>
      if p.allowed i then some (field true c+p.bits i,p.resolve {} i (2^p.bits i-1),c.1.val,p.direct)
      else none
  for k in [8:74] do
    let mut hi := 0
    let mut same := 0
    let mut post := 0
    let mut direct := 0
    for (charge,d,i,j) in bounds do
      if charge > k then continue
      if hi < d then
        hi := d
        same := 0
        post := i
        direct := j
      if hi == d then same := same+1
    unless hi ≤ extended k && (k < 13 || k > 68 || hi == extended k) do
      throw <| IO.userError s!"estimate {k}"
    IO.println s!"{k},{hi},{extended k},{same},{post},{direct},{extended k-hi}"
