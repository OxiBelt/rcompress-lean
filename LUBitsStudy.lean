import RCompress.Formats.Brotli.Reference.ExactLength

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "length,distances,tail,ordinaryPeak,widePeak,minBytes,maxBits"
  let ds := [1,16,17,48,49,112,113,65535,2^23,67108860,67108861,536870992,ordinaryMax,
    ordinaryMax+1,2^32,2^62-16,addressMax,wideMax]
  for n in [4:32] do
    let mut small := 0
    let mut large := 0
    let mut least := 100
    let mut high := 0
    for d in ds do
      let c := Singleton.choose d
      let p := bytePrice n d
      let w := bits n d
      for m in [1,4,31,37,541] do
        unless (c.write n m).length == p && (c.raw n m).length == w &&
            p ≤ 19 && (p ≤ 13 || d > ordinaryMax) do throw <| IO.userError "bytes"
      if d ≤ ordinaryMax then small := max small p else large := max large p
      least := min least p
      high := max high w
    IO.println s!"{n},{ds.length},{lengthFee n},{small},{large},{least},{high}"
