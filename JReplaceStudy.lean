import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedReplace

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  let uneven := trained [.lit 0,.copy 1 4,.copy 2 4,.copy 3 4,.copy 3 4,.copy 3 4,.copy 3 4]
  IO.println "book,width,cap,length,pairs,saturated,wrong_accept,wrong_reject,decreasing"
  for (b,id) in [Learned.dense,uneven,Extreme.model].zipIdx do
    for w in [2,3,4,8,12,16] do
      for cap in [w,2*w-3,2*w-2,2*w+1] do
        let ds := (List.range' 1 cap).filter (fun d => decide (Live b.books d))
        let test := Test.flat (Reprice.fees b.books 4096) b.fixed
        for n in [3,4,w+1,16] do
          if PrefixCode.width b.books.literals (lengthSymbol n) == 0 then continue
          let mut falsePos := 0
          let mut falseNeg := 0
          let mut falling := 0
          for d in ds do
            for e in ds do
              let full := test.usable w cap (.copy d n) (.copy e n)
              let short := decide (Beats b.books w d e)
              if short && !full then falsePos := falsePos+1
              if !short && full then falseNeg := falseNeg+1
              if d > e && Skyline.fee b.books d < Skyline.fee b.books e then
                falling := falling+1
          let safe := decide (2*w-2 ≤ cap)
          unless !safe || falsePos+falseNeg == 0 do throw <| IO.userError "saturation"
          IO.println s!"{id},{w},{cap},{n},{ds.length^2},{safe},{falsePos},{falseNeg},{falling}"
