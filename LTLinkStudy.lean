import RCompress.Formats.Brotli.Scalars.ProgressionBridge

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "source,all,comparisons,accepted,aliases"
  let seeds : List Bytes := [[],[0],[192,255],[224,31,255],[240,0,0,0],
    [128,240,192,10,247],[0,192,0],[248,255,128,129]]
  for (xs,i) in seeds.zipIdx do
    for every in [false,true] do
      let mut accepted := 0
      let mut sum := 0
      for ys in [xs,wire every 32768 xs,applyShift every 32768 xs,xs.reverse,[1,192,2]] do
        let result := (Mask.scan every .any xs ys).toSpan
        unless result == inferShift every xs ys && expand result == brute every xs ys do
          throw <| IO.userError "aliases"
        if let some r := result then
          accepted := accepted+1
          sum := sum+r.count
      IO.println s!"{i},{every},5,{accepted},{sum}"
