import RCompress.Formats.Zstd.Reverse.TenBytes

open RCompress LZ Zstd Backward Floor Ten

def main : IO Unit := do
  IO.println "path,literals,copies,assignments,explicit,joint,ties,issues3,issues4"
  for (ts,i) in (LZ.enumerate Group.limits [] source).zipIdx do
    let old := (Joined.Stored.body ts).length
    let choices := assignments initial (asks 0 ts)
    let prices := choices.map fun z => (Search.serialize ts z.1).length
    let best := prices.min?.getD 0
    let n := ts.length
    unless Ten.check ts && best > 0 && prices == choices.map (fun z => measure ts z.1)
        && old == Joined.Stored.measured ts do throw <| IO.userError "census"
    let cost (w : Nat) := (Wave.Direct.plan w (Wave.Shortcut.program 131071 ts)).length
    let literals := (Group.pool ts).length
    IO.println s!"{i},{literals},{n-literals},{choices.length},{old},{best},{prices.count best},{cost 3},{cost 4}"
