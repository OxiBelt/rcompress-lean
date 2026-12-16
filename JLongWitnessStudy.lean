import RCompress.Formats.Deflate.Learned.LearnedRunOptima

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "fresh,copies,bits,issues,decode_width,actual_tasks"
  for f in [false,true] do
    let b := Learned.Run.book f
    let r := Learned.Run.query f
    let xs := Reach.schedule b .widths .binary r
    unless xs.length == 8 do throw <| IO.userError "frontier"
    for k in [:8] do
      let ts := Learned.Run.plan f k
      let us := Direct.Period.witness ts r.width r.work.cap
      let price := (232-k,Learned.Run.work f k)
      unless b.bitCount ts == price.1 && us.length == price.2 &&
          (xs.map Solution.price).contains price &&
          readStream .complete 32768 r.history r.source.length (b.raw ts) ==
            some (r.source,[]) do throw <| IO.userError "attainment"
      IO.println s!"{f},{k},{price.1},{price.2},{r.width},{us.length}"
