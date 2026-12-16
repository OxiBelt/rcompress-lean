import RCompress.Formats.Deflate.Learned.DistanceHole

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "seed,used,symbols,prices,missing_first_six,cheapest,highest"
  for k in [:18] do
    let ts := (List.range (12*k)).map fun i =>
      Token.copy (1+((3*i*i+7*i+k*31)%(2^(min 15 k)))) (3+i%256)
    let b := Training.train ts
    let cost := rates b
    let skipped := (List.range' 1 6).filter fun n => !cost.contains n
    unless !skipped.isEmpty && cost.eraseDups.length ≤ 27 do throw <| IO.userError "gap"
    let use := PrefixCode.used b.distances 15
    let field := String.intercalate "/" (skipped.map toString)
    IO.println s!"{k},{use},{cost.length},{cost.eraseDups.length},{field},{cost.min?.getD 0},{cost.max?.getD 0}"
