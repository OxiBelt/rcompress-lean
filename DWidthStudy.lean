import RCompress.Formats.Container.DirectoryPrice

open RCompress RCompress.Container RCompress.Container.Placement
open RCompress.Container.Placement.Trials

def main : IO Unit := do
  unless roots selfConsistent == [9,10] && solve selfConsistent == 9 do
    throw <| IO.userError "two roots"
  IO.println "exponent,rows,echo_moves,cases,roots,ambiguous,one_reprice_fails,max_growth,max_events"
  for k in [1:9] do
    for n in [1,2,4,8,16] do
      for echo in [false,true] do
        let mut rootCount := 0
        let mut multi := 0
        let mut once := 0
        let mut extra := 0
        let mut maxEvents := 0
        for lag in [0:129] do
          let t := shape k n lag echo
          let hits := roots t
          let size := solve t
          let start := actual t 0
          let guess := actual t start
          unless hits.head? == some size && actual t size == size &&
              (events t).length == 8*(n+echo.toNat) do
            throw <| IO.userError s!"geometry {k}/{n}/{lag}"
          rootCount := rootCount+hits.length
          if hits.length > 1 then multi := multi+1
          if guess != size then once := once+1
          extra := max extra (size-start)
          maxEvents := max maxEvents (events t).length
        IO.println s!"{k},{n},{echo},129,{rootCount},{multi},{once},{extra},{maxEvents}"
