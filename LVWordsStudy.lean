import RCompress.Formats.Brotli.Reference.FullPopulation

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  IO.println "length,builtinPopulation,builtinTransforms,wordsUpper,opsUpper,bothCustom"
  for n in [4:32] do
    let p := population s.dict.words.depths n
    let t := s.dict.transforms.size
    unless p ≤ 2048 && t == 121 && p*255 < fullCapacity && 32768*t < fullCapacity do
      throw <| IO.userError "builtin"
    IO.println s!"{n},{p},{t},{p*255},{32768*t},{fullCapacity}"
