import RCompress.Formats.Zstd.Reverse.DemandDistinct

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "case,alphabet,distinct_distances,generated,structural,normalized,domains"
  let cases := [[],[1],[1,1],[1,4,8],[8,4,1,8],[1,31,32,127,131071],[2,3,7,64,255,1024]]
  for (ds,id) in cases.zipIdx do
    let raw := Alphabet.menu ds
    let valid := Alphabet.menu ds.eraseDups
    let norm := raw.map fun k => Backward.pack (some k)
    let domain := raw.map fun k => expand (some k)
    unless raw.length == Alphabet.bound ds.length &&
        valid.eraseDups.length == valid.length &&
        (valid.map fun k => expand (some k)).eraseDups.length == valid.length do
      throw <| IO.userError "domain"
    IO.println s!"{id},{ds.length},{ds.eraseDups.length},{raw.length},{raw.eraseDups.length},{norm.eraseDups.length},{domain.eraseDups.length}"
