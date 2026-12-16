import RCompress.Formats.Brotli.Reference.NumericInverse

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "large,postfix,directNibble,budget,endpoint,checked,allowed"
  for l in [false,true] do
    for c in configs do
      let p := params l c
      for w in [:p.cap+1] do
        let m := reach p w
        let mut legal := 0
        let mut tests := 0
        for d in [1,p.direct,p.direct+1,m/2,m-1,m] do
          if d == 0 || d > m then continue
          let i := numeric p d
          unless i.code < p.afterDirect+2*w*p.scale && p.bits i.code ≤ w &&
              p.resolve {} i.code i.extra == d do throw <| IO.userError "inverse"
          if p.allowed i.code then legal := legal+1
          tests := tests+1
        IO.println s!"{l},{c.1.val},{c.2.val},{w},{m},{tests},{legal}"
