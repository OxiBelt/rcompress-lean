import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineFilter

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline

def main : IO Unit := do
  IO.println "book,width,sets,occupied,survivors,prune_tests"
  for (b,id) in [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model].zipIdx do
    for w in [1,2,4,8,16,32,64,8194,16385] do
      let mut active := 0
      let mut kept := 0
      let mut cost := 0
      for j in [:32] do
        let ds := offsets.zipIdx.filterMap (fun (x,i) =>
          if (j*13+i*3)%7 < 2 then none else some (min x.last (x.base+j%11)))
        let xs := Bank.partialSet b.books w ds
        let test (d : Nat) :=
          xs.all (fun e => d == e || !decide (Beats b.books w e d))
        let expected := xs.filter test
        let zs := frontier b.books w xs
        unless expected == zs do throw <| IO.userError "winner"
        active := active+xs.length
        kept := kept+zs.length
        cost := cost+(Skyline.order b.books w).cost xs
      IO.println s!"{id},{w},32,{active},{kept},{cost}"
