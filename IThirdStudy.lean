import RCompress.Formats.Zstd.Reverse.PriceOrientation

open RCompress Zstd Backward Backward.Deferred Deferred.Reduce

def main : IO Unit := do
  IO.println "alphabet,triples,histories,cases,forced,orientation_changes"
  for n in [3:9] do
    let ds := List.range' 1 n
    let mut instances := 0
    let mut forced := 0
    let mut diff := 0
    let mut checks := 0
    let histories : List Repeats := [initial,⟨1,1,1⟩,⟨3,4,5⟩,⟨5,6,1⟩,⟨12,13,14⟩]
    for a in ds do
      for b in ds.erase a do
        for c in (ds.erase a).erase b do
          instances := instances+1
          for r in histories do
            for pos in [false,true] do
              for last in [false,true] do
                let fee := (third a b c pos last).pay r 0
                let shifted := !pos && c+1 == a
                let expect := if shifted then Anchor.charge last 2 else (third b a c true last).pay r 0
                unless fee == expect do throw <| IO.userError "shifted"
                if shifted then forced := forced+1
                if fee != (third b a c pos last).pay r 0 then diff := diff+1
                checks := checks+1
    IO.println s!"{n},{instances},{histories.length},{checks},{forced},{diff}"
