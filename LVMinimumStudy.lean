import RCompress.Formats.Brotli.Reference.MinimumFile

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "prefixDelta,activeMissing,mass,requiredPrefix,minimumSize,fits"
  for lost in [:65] do
    let mass := fullCapacity*(64-lost)+almost*lost
    for gap in [0,768,769,32767,32768] do
      let minL := ordinaryMax+1-mass
      let need := minL+132007
      let fits := need ≤ firstSize+gap
      unless (decide fits) == decide (32768*lost ≤ gap) do throw <| IO.userError "excess"
      IO.println s!"{gap},{lost},{mass},{minL},{need},{decide fits}"
