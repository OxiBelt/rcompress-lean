import RCompress.Formats.Brotli.Reference.DistanceCover

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "distance,price,compatible,requiredLarge,post,nibble"
  for d in [16,48,112,536871000,536871001,2^62,wideMax] do
    let q := Singleton.choose d
    let mut hits := 0
    for l in [false,true] do
      for c in configs do
        if could (l,c) d q.price then hits := hits+1
    unless menu.contains (key q) && hits > 0 && (d > ordinaryMax || hits == 1) do
      throw <| IO.userError "cover"
    IO.println s!"{d},{q.price},{hits},{q.window.large},{q.config.1.val},{q.config.2.val}"
