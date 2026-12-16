import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineProduct

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let h : Bytes := [0,0,0]
  let books := [Skyline.Unsaturated.studyBook,Skyline.FarChoice.studyBook,Learned.dense,Extreme.model]
  IO.println "book,width,cap,queries,paths,pairs,bits,bytes"
  for (b,id) in books.zipIdx do
    for (w,c) in [(1,1),(2,3),(4,4),(4,6),(8,14)] do
      let mut count := 0
      let mut blocks := 0
      let mut bits := 0
      let mut pairs := 0
      let mut queries := 0
      for n in [:6] do
        for code in [:2^n] do
          let v := (List.range n).map (fun i => UInt8.ofNat (code/2^i%2))
          let r := JointFixed.Request.full h v 7 w c
          let raw := product b r
          let xs := Skyline.Schedule.cached b r .tree
          let ys := (project xs).map bytePrice
          let bit := Joint.Oracle.pareto raw
          let aligned := Joint.Oracle.pareto (raw.map roundPrice)
          unless bit.length == xs.length && bit.all (xs.map Solution.price).contains &&
              aligned.length == ys.length && aligned.all ys.contains do
            throw <| IO.userError "frontier"
          for x in xs do
            unless x.run w c h == some v && (x.tasks w c).length == x.price.2 &&
                readStream .complete 32768 h n (b.raw x.tokens++[23]) == some (v,[23]) do
              throw <| IO.userError "replay"
          queries := queries+1
          pairs := pairs+raw.length
          count := count+(paths b r).length
          bits := bits+bit.length
          blocks := blocks+ys.length
      IO.println s!"{id},{w},{c},{queries},{count},{pairs},{bits},{blocks}"
