import RCompress.Formats.Deflate.Coupled.TinyMetadata

open RCompress Deflate Deflate.Coupled PrefixCode

def main : IO Unit := do
  IO.println "zero_width,one_width,big_width,remaining,at_least"
  let mut smallest := 1000
  for a in [1:8] do
    for b in [1:8] do
      for c in [1:8] do
        let occupied := scaledUnit 7 a+scaledUnit 7 b+scaledUnit 7 c
        if occupied > 128 then continue
        let cost := 3+2+68+2*(c+7)+2*a+2*b+1
        unless cost ≥ 98 do throw <| IO.userError "coupled"
        smallest := min smallest cost
        IO.println s!"{a},{b},{c},{128-occupied},{cost}"
  unless smallest == 98 do throw <| IO.userError "minimum"
