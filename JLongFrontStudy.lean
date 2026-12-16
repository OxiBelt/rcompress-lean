import RCompress.Formats.Deflate.Learned.LearnedRunFront

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "fresh,layout,policy,bits,bytes,fastest,slowest,rounded_issues"
  for f in [false,true] do
    let b := Learned.Run.book f
    let r := Learned.Run.query f
    let desired := (List.range 8).map (Learned.Run.price f)
    for (layout,u) in Quote.menu.zipIdx do
      for (m,id) in Wave.Local.Skip.options.zipIdx do
        let xs := Reach.schedule b layout m r
        let ys := project xs
        let issued := xs.map (·.price.2)
        unless xs.length == 8 && desired.all (xs.map Solution.price).contains &&
            ys.map bytePrice == [(29,1)] && xs.all (fun x => (b.raw x.tokens).length == 29)
          do throw <| IO.userError "projection"
        let price := (ys.map Solution.price).headD (0,0)
        IO.println s!"{f},{u},{id},{xs.length},{ys.length},{issued.min?.getD 0},{issued.max?.getD 0},{price.2}"
