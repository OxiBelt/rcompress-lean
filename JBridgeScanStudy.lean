import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.SkylineScan

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,width,items,tests,survivors"
  for (b,id) in [Learned.dense,Extreme.model].zipIdx do
    for w in [1,2,4,8,16,32,64,256,8194,16385] do
      let ds := offsets.flatMap fun t => [t.base,t.last]
      let xs := Bank.partialSet b.books w ds
      let mut count := 0
      let result := scan b.books w xs
      for lo in [0,w/2,w] do
        for hi in [0,4,8,16,28,29] do
          for k in [:xs.length+1] do
            let left := xs.take k
            let right := xs.drop k
            let l := summary b.books w left
            let r := summary b.books w right
            let a := scan b.books w left lo (min r.cost hi)
            let c := scan b.books w right (max lo l.lane) hi
            unless a++c == result lo hi do throw <| IO.userError "boundary"
            count := count+1
      IO.println s!"{id},{w},{xs.length},{count},{(result 0 29).length}"
