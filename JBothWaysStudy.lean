import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineOrder

open RCompress Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "book,width,ordered_pairs,earlier_wins,later_wins,neither"
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook].zipIdx do
    let ds := (offsets.flatMap (fun t => [t.base,t.last])).filter fun d => decide (Skyline.Live b.books d)
    for w in [1,2,4,8,16,64,512,8194,16385] do
      let key := Skyline.key b.books w
      let fee := Skyline.fee b.books
      let mut compared := 0
      let mut first := 0
      let mut last := 0
      for i in ds do
        for j in ds do
          if key i ≥ key j then continue
          let a := decide (min w i ≥ min w j)
          let z := decide (fee j ≤ fee i)
          unless a == decide (Skyline.Beats b.books w i j) &&
              z == decide (Skyline.Beats b.books w j i) && !(a && z) do
            throw <| IO.userError "direction"
          compared := compared+1
          if a then first := first+1
          if z then last := last+1
      IO.println s!"{id},{w},{compared},{first},{last},{compared-first-last}"
