import RCompress.Formats.Container.TileEstimate

open RCompress RCompress.Container Tiles Tiles.Density

def main : IO Unit := do
  IO.println "first,last,cases,exact,over_one,over_two,max_estimate"
  for (a,b) in [(0,3),(4,31),(32,103),(104,1023),(1024,8191),(65536,65567),(262144,262175)] do
    let mut row := roll base a
    let mut sharp := 0
    let mut oneMore := 0
    let mut twoMore := 0
    for i in [a:b+1] do
      let actual := if row.here == 1 then 0 else (row.here-1).log2+1
      let bound := estimate i
      unless actual ≤ bound && bound ≤ actual+2 do throw <| IO.userError "capacity"
      if bound == actual then sharp := sharp+1
      else if bound == actual+1 then oneMore := oneMore+1
      else twoMore := twoMore+1
      row := row.step
    IO.println s!"{a},{b},{b+1-a},{sharp},{oneMore},{twoMore},{estimate b}"
