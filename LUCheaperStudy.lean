import RCompress.Formats.Brotli.Reference.OrdinaryMinimum

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "budget,first,last,count,firstFee,lastFee,successor"
  for k in [6:35] do
    let lower := regular (k-1)+1
    let hi := regular k
    let after := if hi == ordinaryMax then 0 else ordinaryPrice (hi+1)
    let start := if hi < lower then 0 else ordinaryPrice lower
    let finish := ordinaryPrice hi
    unless finish ≤ k && (hi < lower || (start == k && finish == k)) &&
      (after == 0 || after > k) do throw <| IO.userError "threshold"
    IO.println s!"{k},{lower},{hi},{hi+1-lower},{start},{finish},{after}"
