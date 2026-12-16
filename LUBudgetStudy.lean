import RCompress.Formats.Brotli.Reference.ExactPrice

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "price,regularMax,wideEnvelope,legalWitness,actual,successor"
  let tests := (List.range 32).map (fun i => regular (i+6)) ++
    (List.range 40).map (fun i => min wideMax (max ordinaryMax (extended (i+29))))
  let mut prev := 0
  for d in tests do
    let k := (Singleton.choose d).price
    let j := if d < wideMax then (Singleton.choose (d+1)).price else 0
    unless prev ≤ k && (j == 0 || j > k) do throw <| IO.userError "monotonicity"
    prev := k
    IO.println s!"{k},{regular (k-1)},{extended (k-14)},{d},{k},{j}"
