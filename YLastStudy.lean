import RCompress.Formats.Zstd.Reverse.LastSubstitution

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "mode,assignments,fixed,identity,extra_literal,peak"
  let ds := [1,2,3,7,8,131071]
  let fields := Alphabet.fields ds
  for (k,id) in ([.firstPair,.lastPair,.minus] : List Link).zipIdx do
    let mut total := 0
    let mut bound := 0
    let mut same := 0
    let mut peak := 0
    for x in ds do
      for y in fields do
        for z in fields do
          let q : Cube := match k with
            | .firstPair => ⟨some x,y,z⟩
            | .lastPair => ⟨y,some x,z⟩
            | _ => ⟨y,z,some x⟩
          let xs := Short.finish q k
          let clean := Backward.normalize q k
          let forced := (Token.lit 0,0)::xs
          unless Backward.compile xs == some (q,clean) && xs.length == Backward.Cost.slots q &&
              Backward.compile forced == some (q,.same) do throw <| IO.userError "final"
          total := total+1
          bound := bound+xs.length
          peak := max peak xs.length
          if clean == Link.same then same := same+1
    IO.println s!"{id},{total},{bound},{same},{total-same},{peak}"
