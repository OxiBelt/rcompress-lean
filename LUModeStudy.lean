import RCompress.Formats.Brotli.Reference.DistanceMode

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "large,postfix,directNibble,direct,alphabet,active,fieldBits,largest"
  for large in [false,true] do
    for c in configs do
      let p := params large c
      let cap := p.cutoff 63
      let codes := (List.range p.alphabet).filter fun j => decide (p.allowed j)
      unless codes == List.range cap do throw <| IO.userError "cutoff"
      let i := cap-1
      let top := p.fromExtra i (2^p.bits i - 1)
      IO.println s!"{large},{c.1.val},{c.2.val},{p.direct},{p.alphabet},{cap},{field large c},{top}"
