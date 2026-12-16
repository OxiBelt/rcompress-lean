import RCompress.Formats.Brotli.Reference.AddressThreshold

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "bindings,full,nonFull,maxAddresses,minimumPrefix,largePrefixNeeded"
  for b in [1:65] do
    for k in [0:b+1] do
      let mass := k*fullCapacity+(b-k)*almost
      let pre := ordinaryMax+1-mass
      unless 2097241 ≤ pre && (pre ≥ 2300000 || (b == 64 && k > 0)) &&
          (pre ≥ 2097241+32768 || k == 64) do throw <| IO.userError "boundary"
      IO.println s!"{b},{k},{b-k},{mass},{pre},{decide (pre > maxPrefix false)}"
