import RCompress.Formats.Zstd.Reverse.FixedRepeatMaximum

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "alphabet,literals,histories,catalog,accepted,minimum,maximum"
  for n in [1,2,3,4,5,8] do
    let ds := List.range' 1 n
    let raw := Alphabet.menu ds
    for l in [0,1] do
      let mut low := 99
      let mut high := 0
      let mut accepted := 0
      for x in ds do
        for y in ds do
          for z in ds do
            let r : Repeats := ⟨x,y,z⟩
            let keys := Backward.Fixed.menu l r
            let ref := raw.filter fun u => decide ((expand (some u)).Holds l r)
            unless keys.length == Backward.Fixed.count l r && keys.length == ref.length &&
                ref.all keys.contains do throw <| IO.userError "domain"
            accepted := accepted+keys.length
            low := min low keys.length
            high := max high keys.length
      IO.println s!"{n},{l},{n^3},{raw.length},{accepted},{low},{high}"
