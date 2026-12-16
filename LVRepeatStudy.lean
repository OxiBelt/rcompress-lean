import RCompress.Formats.Brotli.Reference.RepeatedBinding

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "prefix,rawIndex,far,cold,earliest,earlyBytes,lateBytes"
  for pre in [2097241,2097300,2098009] do
    for rest in [0,1,10,59,100,768] do
      let idx := 64*fullCapacity-1-rest
      let earlier := idx%fullCapacity
      let first := pre+1+earlier
      let late := pre+1+idx
      unless first ≤ ordinaryMax && bytePrice 4 first ≤ bytePrice 4 late do
        throw <| IO.userError "alias"
      IO.println s!"{pre},{idx},{decide (ordinaryMax < late)},{late},{first},{bytePrice 4 first},{bytePrice 4 late}"
