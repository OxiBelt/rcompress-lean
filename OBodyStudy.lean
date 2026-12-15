import RCompress.Formats.Container.ChunkFeed

open RCompress RCompress.Wire RCompress.Container RCompress.Container.Stream
open RCompress.Container.Stream.Trials

def main : IO Unit := do
  IO.println "case,cap,bytes,status,calls,tail,peak_pending_bytes,partitions"
  for (label,xs) in casesList do
    for cap in [0,3,16,127,128,full] do
      let p := chunk cap
      let answer := p.feed p.start xs
      let ops := p.calls p.start xs
      let mut peak := 0
      let mut cuts := 0
      for i in [0:xs.length+1] do
        let a := xs.take i
        let (s,r) := p.feed p.start a
        let (g,t) := p.feed s (r++xs.drop i)
        unless Scanner.finish (s,r) == spec cap a && project g == project answer.1 &&
            t == answer.2 && ops ≤ 9+cap && p.calls p.start a + p.calls s (r++xs.drop i) == ops do
          throw <| IO.userError s!"split {label}/{cap}/{i}"
        peak := max peak (count s)
        cuts := cuts+1
      let status := match answer.1 with
        | .need _ => "waiting"
        | .accept _ => "ok"
        | .reject => "rejected"
      if label == "giant" && cap < full then
        unless status == "rejected" && answer.2 == [1,2,3] do throw <| IO.userError "giant"
      IO.println s!"{label},{cap},{xs.length},{status},{ops},{answer.2.length},{peak},{cuts}"
