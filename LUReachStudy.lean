import RCompress.Formats.Brotli.Reference.ExtraSpan

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "large,postfix,directNibble,legal,spans,strict,largest"
  for large in [false,true] do
    for c in configs do
      let p := params large c
      let mut tests := 0
      let mut strict := 0
      let mut hi := 0
      for tag in [:p.alphabet] do
        if !decide (p.allowed tag) then continue
        for x in [0,2^p.bits tag-1] do
          let d := p.resolve {} tag x
          let u := max 16 (reach p (p.bits tag))
          unless d > 0 && d ≤ u do throw <| IO.userError "extent"
          if d < u then strict := strict+1
          tests := tests+1
          hi := max hi d
      IO.println s!"{large},{c.1.val},{c.2.val},{p.cutoff 63},{tests},{strict},{hi}"
