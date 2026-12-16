import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineRefreshCost

open RCompress LZ Deflate Deflate.Learned Deflate.Learned.Skyline

def main : IO Unit := do
  IO.println "book,width,shape,spans,levels,enabled_lengths,changes,scans,tokens"
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook,trained []].zipIdx do
    for w in [4,16,128] do
      for shape in [:4] do
        let ss := (List.range 128).map fun j =>
          let d := if shape == 2 then 128-j else j+1
          let limit := if shape == 0 then 130 else if shape == 3 then 130-j/16 else 130-j
          Span.mk d 3 limit
        let q := JointFixed.Calendar.build 130 ss
        let result := Schedule.lazyRun b.books w 130 q .scalar 128
        let active := Schedule.hits b.books 130 128
        let z := result.store
        unless z.reads ≤ min active ss.length && z.reads ≤ z.changes &&
            z.changes ≤ ss.length && result.tokens.length ≤ active * slots w &&
            result.tokens == (Schedule.run b.books w 130 q .scalar 128).tokens do
          throw <| IO.userError "limits"
        IO.println s!"{id},{w},{shape},{ss.length},128,{active},{z.changes},{z.reads},{result.tokens.length}"
