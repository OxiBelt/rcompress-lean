import RCompress.Formats.Zstd.Joint.ExactKeys

open RCompress Zstd Zstd.Joined.Stored

def main : IO Unit := do
  IO.println "meter,horizon,pairs,matching,equal_now_but_diverge,exceptional"
  let counts := [0,1,2,31,32,125,126,127,128,4095,4096,32511,32512,65536]
  for (k,id) in ([.raw,.constant,.sequences] : List Kind).zipIdx do
    for h in [0,1,2,31,32,127,128,4064,4095,4096,32384,32512] do
      let mut same := 0
      let mut stale := 0
      let mut extra := 0
      let c := k.meter
      for x in counts do
        let cx := k.code h x
        if cx.isNone then extra := extra+1
        for y in counts do
          let e := cx == k.code h y
          let exact := (c.margin x y h).value + (c.margin y x h).value == 0
          unless e == exact do throw <| IO.userError "distinct"
          if e then same := same+1
          else if c.pay x == c.pay y then stale := stale+1
      IO.println s!"{id},{h},{counts.length^2},{same},{stale},{extra}"
