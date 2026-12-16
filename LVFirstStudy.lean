import RCompress.Formats.Brotli.Reference.EarliestFloor

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "distance,shortestFee,regularChoices,largeChoices,forced"
  for d in [ordinaryMax-7:ordinaryMax+9] do
    let ordinary := Singleton.enumerate false d
    let extended := Singleton.enumerate true d
    unless ordinary.isEmpty == decide (ordinaryMax < d) && !extended.isEmpty do
      throw <| IO.userError "profile"
    IO.println s!"{d},{(Singleton.choose d).price},{ordinary.length},{extended.length},{ordinary.isEmpty}"
