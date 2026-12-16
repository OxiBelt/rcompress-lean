import RCompress.Formats.Brotli.Reference.ComponentPrice

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "length,population,words,minimumRecipes,allShift,headerDelta"
  let simple : Recipes := ⟨[],List.replicate 255 ⟨0,0,0⟩,[]⟩
  let shift : Recipes := ⟨[],List.replicate 255 ⟨0,0,21⟩,List.replicate 255 1⟩
  for n in [4:32] do
    let sizes := (List.replicate 28 (0 : UInt8)).set (n-4) 15
    let bytes := offset (Words.sizes sizes) 32
    unless bytes == 32768*n && simple.put.length == 769 && shift.put.length == 1279 &&
        131100 ≤ bytes+28 do throw <| IO.userError "population"
    IO.println s!"{n},32768,{28+bytes},{simple.put.length},{shift.put.length},{shift.put.length-simple.put.length}"
