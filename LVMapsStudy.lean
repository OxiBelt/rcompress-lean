import RCompress.Formats.Brotli.Reference.FullBindings

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "length,fullBindings,prefix,groups,wordCost,recipeCost,bindingCost,minimumFile"
  for n in [4:32] do
    for b in [60:65] do
      let pre := ordinaryMax+1-b*fullCapacity
      let groups := (Wire.Varint.put pre).length
      let w := 28+32768*n
      let r := 769
      let mapping := 2+2*b
      let total := 4+groups+pre+w+r+mapping
      unless total ≥ 2229248 && (total != 2229248 || (n == 4 && b == 64)) do
        throw <| IO.userError "layout"
      IO.println s!"{n},{b},{pre},{groups},{w},{r},{mapping},{total}"
