import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineAlgebra

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,width,items,cuts,lane,price"
  for (b,id) in [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model].zipIdx do
    for w in [1,2,4,8,16,32,64,256,8194,16385] do
      let xs := Bank.partialSet b.books w (offsets.flatMap (fun t => [t.base,t.last]))
      let z := summary b.books w xs
      for k in [:xs.length+1] do
        let a := summary b.books w (xs.take k)
        let c := summary b.books w (xs.drop k)
        unless combine a c == z && combine c a == z && combine a a == a do
          throw <| IO.userError "composition"
      IO.println s!"{id},{w},{xs.length},{xs.length+1},{z.lane},{z.cost}"
