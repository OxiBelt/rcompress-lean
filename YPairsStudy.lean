import RCompress.Formats.Zstd.Reverse.BoundaryPair

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "distance,value,requirements,live,miss_fresh,miss_literal,opposite,tests"
  let f := none :: [1,2,3,4].map some
  for d in [1,2,3,4] do
    for v in [1,2,3,d+3] do
      let mut count := 0
      let mut live := 0
      let mut missA := 0
      let mut missB := 0
      let mut diff := 0
      let mut checks := 0
      for x in f do
        for y in f do
          for z in f do
            let post : Boundary := ⟨some ⟨x,y,z⟩,none⟩
            let q := post.prepend (.copy d 3) v
            count := count+1
            if q.live then live := live+1
            if q.fresh.isNone then missA := missA+1
            if q.afterLiteral.isNone then missB := missB+1
            for r in [Zstd.initial,⟨d,d,d⟩,⟨d+1,d,3⟩] do
              let a := decide (q.Holds 0 r)
              let b := decide (q.Holds 1 r)
              if a != b then diff := diff+1
              for n in [0,1,37] do
                let expected := (Zstd.resolve r n v).any fun s =>
                  s.first == d && decide (post.Holds 0 s)
                let previous := q.prepend (.lit 65) 0
                unless expected == decide (q.Holds n r) &&
                    b == decide (previous.Holds n r) do throw <| IO.userError "context"
                checks := checks+1
      IO.println s!"{d},{v},{count},{live},{missA},{missB},{diff},{checks}"
