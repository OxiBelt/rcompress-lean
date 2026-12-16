import RCompress.Formats.Brotli.Scalars.MatchingOracle

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  let base : List Bytes := [[],[65,98,99,0],[128,97,192,33],[193,15,244,19,251,7],
    [224,192,127],[239,85,255,128,11],[240,97,98,99],[247,255,255,255],[241,88,89]]
  IO.println "source,all,target,matches,smallest,exhaustive"
  for (xs,i) in base.zipIdx do
    for every in [false,true] do
      let choices := [xs,xs++[7],applyShift every 32768 xs,
        applyShift every 2097151 xs,applyShift every 2064384 xs]
      for (ys,t) in choices.zipIdx do
        let found := expand (inferShift every xs ys)
        let all := brute every xs ys
        unless all == found do throw <| IO.userError "miss"
        IO.println s!"{i},{every},{t},{found.length},{found.head?.getD 65536},{all.length}"
