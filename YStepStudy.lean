import RCompress.Formats.Zstd.Reverse.DemandStep

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "literals,value,checks,accepted,initial_only,duplicate_slots"
  let qs : List Need := [none,some Backward.any,some ⟨some 1,none,none⟩,
    some ⟨none,some 1,none⟩,some ⟨none,none,some 1⟩,some ⟨some 2,some 3,some 1⟩]
  for l in [0,1,131071] do
    for v in [:9] do
      let mut checked := 0
      let mut accepted := 0
      let mut initialOnly := 0
      let mut duplicates := 0
      for d in [:6] do
        for q in qs do
          let pre := Backward.pull l d v q
          for x in [:5] do
            for y in [:5] do
              for z in [:5] do
                let r : Repeats := ⟨x,y,z⟩
                let f := (Zstd.resolve r l v).any (fun s =>
                  s.first == d && decide (Backward.accepts q s))
                unless f == decide (Backward.accepts pre r) do
                  throw <| IO.userError "resolve"
                checked := checked+1
                if f then
                  accepted := accepted+1
                  if x == y || x == z || y == z then duplicates := duplicates+1
          if Backward.accepts pre Zstd.initial then initialOnly := initialOnly+1
      IO.println s!"{l},{v},{checked},{accepted},{initialOnly},{duplicates}"
