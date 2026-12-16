import RCompress.Formats.Brotli.Reference.WideChoice

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "budget,distance,tag,extra,fee,allowed,optimalHere"
  let p := params true wide
  for k in [13:69] do
    let point := extended k
    for d in [point-1,point,point+1] do
      let i := numeric p d
      let allowed := decide (p.allowed i.code)
      unless p.resolve {} i.code i.extra == d && allowed == decide (d ≤ wideMax) &&
          (d > wideMax || fee true wide i == (if d > point then k+1 else k)) do
        throw <| IO.userError s!"extent {d}"
      IO.println s!"{k},{d},{i.code},{p.bits i.code},{fee true wide i},{allowed},{decide (240 < d ∧ d ≤ wideMax)}"
