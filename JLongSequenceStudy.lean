import RCompress.Formats.Deflate.Learned.LearnedRunSequence

open RCompress LZ Wave Wave.Direct Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "fresh,width,k,bits,grouped,spread,changed"
  for f in [false,true] do
    let book := Learned.Run.book f
    for w in [1,2,3,4,8,16,32,64,70,71,128] do
      for k in [:8] do
        let r := Learned.Run.atWidth f w
        let ts := Learned.Run.place f w k
        let us := Learned.Run.plan f k
        let raw := book.raw ts
        let fees := book.bitCount ts
        let cost := Period.cost w 1 ts
        let price := Period.cost w 1 us
        unless Learned.Run.count ts == k && fees == 232-k && cost ≤ price &&
            readStream .complete 32768 r.history r.source.length raw == some (r.source,[]) do
          throw <| IO.userError "legal"
        IO.println s!"{f},{w},{k},{fees},{price},{cost},{ts != us}"
