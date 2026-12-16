import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedRepeatFees

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,length,edges,classes,usable_classes"
  let books := [trained [],trained [.lit 0,.copy 2 3,.copy 32768 257],Learned.dense,Extreme.model]
  for (b,id) in books.zipIdx do
    let rate := Quote.reader b .widths
    for n in [3,4,12,16,65,257,258] do
      let both := offsets.flatMap fun band => [Token.copy band.base n,.copy band.last n]
      for ts in [(List.range' 1 16).map (fun d => Token.copy d n),
          (List.range' 12345 256).map (fun d => Token.copy d n),both] do
        let keys := Learned.Census.groups ts
        unless keys.length ≤ 30 && keys.length == keys.eraseDups.length &&
            ts.all (fun t => keys.contains (Learned.Census.field t) &&
              rate t == Learned.Census.amount b (Learned.Census.field t)) do
          throw <| IO.userError "fee"
        let count := keys.countP (fun k => Learned.Census.amount b k > 0)
        IO.println s!"{id},{n},{ts.length},{keys.length},{count}"
